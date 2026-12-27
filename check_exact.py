#!/usr/bin/env python3
"""Exact checks (integers and fractions only, standard library) for the second note on Erdos problem 811.
Every failed check raises, so the exit code is not zero. No check uses the assert statement."""
import sys, time, random, itertools
from fractions import Fraction as Fr
from math import comb, isqrt

START, LIMIT, counts = time.time(), 600, {}

class Failure(Exception):
    pass

def need(cond, msg):
    if time.time() - START > LIMIT:
        raise Failure("time limit")
    if not cond:
        raise Failure(msg)
    counts[msg.split(":")[0]] = counts.get(msg.split(":")[0], 0) + 1

def must_fail(fn, name, reason):
    try:
        fn()
    except Failure as e:
        if str(e) != reason:
            raise Failure("control %s failed for another reason: %s" % (name, e))
        print("  control rejected as expected:", name)
        return
    raise Failure("CONTROL ACCEPTED: " + name)

def root_ceil(x, k):
    """least integer z >= 0 with z^k >= x"""
    lo, hi = 0, 1
    while hi ** k < x: hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** k >= x: hi = mid
        else: lo = mid
    return hi if x > 0 else 0

# ---------------------------------------------------------------- 1. parameters
def reserve(m, case):
    """J, R, and for the last ear: two types (p,h), reserved R*, skipped, least length"""
    J = (m - 1).bit_length()                                  # ceil(log2 m)
    if case == 1:
        a, b, least = (root_ceil(4 * m * m, 3) + 1, 2), (root_ceil(27 * m * m, 3), 1), root_ceil(216 * m * m, 3)
    elif case == 2:
        p = root_ceil(8 * m, 2) + 1
        a, b, least = (p, 2), (p, 2), root_ceil(36 * m, 2)
    else:
        a, b, least = (2 * J, J), (2 * J, J), 12 * J + 6
    return J, 4 * J + 2, a, b, a[0] + b[0] + 2, a[1] + b[1], least

def closeness(m, t, typ, D):
    return Fr(m * t + 1, t) * (Fr(1, comb(*typ)) + Fr(1, D)) - 1

def parameters(m, case, target=Fr(8, 100)):
    t = 8 * m ** 3
    J, R, a, b, Rs, skip, ls = reserve(m, case)
    need(2 ** J >= m and 3 * R == 12 * J + 6, "parameters: J")
    need(ls >= Rs + 2 * J, "parameters: (3)")
    tiny = isqrt(m) // 4                                       # edges of tiny ears
    # (4): the worst case is A = 0, ordinary ears as many as possible, last ear as short as possible
    rest = m - tiny - Fr(m - ls, 3) - Rs
    need(rest >= Fr(58, 100) * m, "parameters: (4)")
    rho = m - tiny - Fr(m, 10) - (Fr(9 * m, 10) - ls) / 3 - Rs
    need(rho >= Fr(523, 1000) * m, "parameters: (5)")
    need((2 * rho - m - 4) * m >= Fr(16, 100) * rho * rho, "parameters: short ears")
    al = closeness(m, t, (2 * J, J), Fr(58, 100) * m)
    need(comb(2 * J, J) >= 40 * m and al < Fr(3, 4), "parameters: ordinary ears")
    D1 = m - tiny - a[0]                                       # last ear, first end
    D2 = m - tiny - (a[0] + 1) - b[0]
    ab = closeness(m, t, a, D1) * closeness(m, t, b, D2)
    need(0 < ab < 1 and ab <= (1 - target) ** 2, "parameters: last ear")
    need(Fr(7 * t * t, 100 * (m * t + 1)) > Fr(m * m, 2), "parameters: bad walks")
    need((tiny * (tiny - 1) // 2) * Fr(2, m) <= Fr(1, 16), "parameters: tiny ears")

def old_theorem(m):
    """the theorem of the first note is contained in the new one: q ears, m >= 2000 q^5"""
    q = root_ceil(m // 2000 + 1, 5) - 1                        # greatest q with 2000 q^5 <= m
    need(2000 * q ** 5 <= m < 2000 * (q + 1) ** 5, "first note: q")
    J = (m - 1).bit_length()
    need(q >= 1 and 64 * q * q <= m and 10 * q * (12 * J + 5) <= m and m >= 4 * J, "first note: tiny and short ears")
    need((m // (2 * q)) ** 3 >= 216 * m * m, "first note: longest ear")

# ---------------------------------------------------------------- 2. the counting identity of Lemma B
def identity(p, h):
    s = 2 * sum(comb(p - 1 - i, h - j) * comb(i, j) * comb(i, j - 1) for i in range(p) for j in range(1, h + 1))
    need(s == comb(p, h) ** 2 - comb(p, h), "identity: Lemma B")

# ---------------------------------------------------------------- 3. the colour budget
def budget(m, case, spare, rnd, short=True):
    """Steps 1 to 4 with explicit sets of colours. Only the bookkeeping is simulated: which colours an
    ear skips is random. Ordinary ears are as short as possible, so there are as many as possible."""
    J, R, a, b, Rs, skip, ls = reserve(m, case)
    lam, e = 12 * J + 6, m - spare
    tiny = [rnd.randint(1, 2) for _ in range(rnd.randint(0, isqrt(m) // 8))]
    A, sh = rnd.randint(0, m // 10) if short else 0, []
    while A >= 3:
        x = rnd.randint(3, min(A, lam - 1)); sh.append(x); A -= x
    left = e - sum(tiny) - sum(sh) - ls
    ordinary = [lam] * (left // lam)
    need(len(ordinary) >= 1, "budget: lengths")
    last = ls + left % lam
    need(sum(tiny) + sum(sh) + sum(ordinary) + last == e and last >= max(ordinary), "budget: lengths")
    free = list(range(m)); rnd.shuffle(free)
    take = lambda k: [free.pop() for _ in range(k)]
    used = take(sum(tiny))
    types = [(a, b)] + [((2 * J, J), (2 * J, J))] * len(ordinary)
    res = [[take(x[0] + 1), take(y[0] + 1)] for x, y in types]
    need(len(free) >= Fr(58, 100) * m, "budget: (4)")
    for x in sh:
        need(len(free) - (x - 3) >= Fr(523, 1000) * m, "budget: (5)")
        used += take(x)
    for i in list(range(1, len(types))) + [0]:
        l = last if i == 0 else ordinary[i - 1]
        (p, h), (pp, hh) = types[i]
        z = l - (p + 1 - h) - (pp + 1 - hh)
        need(z >= 0, "budget: length of z")
        need(len(free) >= z, "budget: no colours left for z")
        w = take(z)
        for d, k in zip(res[i], (h, hh)):
            out = set(rnd.sample(d[1:], k))
            w += [c for c in d if c not in out]
            free += out
        need(len(w) == l, "budget: length of the word")
        used += w
    need(len(used) == e == len(set(used)), "budget: colours used twice")
    return len(ordinary) + 1

# ---------------------------------------------------------------- 4. colourings, Lemmas B and C
def cyclic(m, t, seed):
    n = m * t + 1
    d = list(range(1, m * t // 2 + 1)); random.Random(seed).shuffle(d)
    col = {}
    for i, x in enumerate(d): col[x] = col[n - x] = i // (t // 2)
    return [[-1 if x == y else col[(x - y) % n] for y in range(n)] for x in range(n)]

def blocks(d, t):
    """2^d blocks, colour g+h between V_g and V_h, repaired so that every degree is t (t even, t >= 2^d)"""
    N, n = 2 ** d, 2 ** d * t + 1
    c = [[-1 if x == y else (x // t) ^ (y // t) if max(x, y) < n - 1 else min(x, y) // t for y in range(n)] for x in range(n)]
    for g in range(1, N):
        for i in range(t): c[g * t + i][i] = c[i][g * t + i] = 0
        r = g - 1
        for x, y in [(t - 1, r)] + [((r + i) % (t - 1), (r - i) % (t - 1)) for i in range(1, t // 2)]:
            c[x][y] = c[y][x] = g
    return c

def balanced(c, m, t):
    n = len(c); need(n == m * t + 1, "balance: order")
    for x in range(n):
        k = [0] * m
        for y in range(n):
            if y != x:
                need(c[x][y] == c[y][x], "balance: symmetric"); k[c[x][y]] += 1
        need(k == [t] * m, "balance: degrees")

def nbrs(c, m):
    nb = [[[] for _ in c] for _ in range(m)]
    for x, row in enumerate(c):
        for y, a in enumerate(row):
            if y != x: nb[a][x].append(y)
    return nb

def T(nb, a, f): return [sum(f[x] for x in row) for row in nb[a]]      # t times the operator
def dot(f, g): return sum(x * y for x, y in zip(f, g))

def lemma_b(nb, t, u, S, p, h, with_D=True):
    """the choice of d_0..d_p in the proof; rows F[j] carry the factor t^(letters used)"""
    n, S, D, N = len(nb[0]), list(S), len(S) - p, comb(p, h)
    need(D >= 1, "Lemma B: size of S")
    e = [0] * n; e[u] = 1
    d0 = S.pop(0); chosen = [d0]
    F = [T(nb, d0, e)] + [[0] * n for _ in range(h)]
    for i in range(p):
        best = None
        for d in S:
            G = [T(nb, d, F[j]) for j in range(h + 1)]
            val = sum(Fr(comb(p - 1 - i, h - j) * dot(G[j], F[j - 1]), t ** (2 * (i + 2 - j))) for j in range(1, h + 1) if j <= i + 1)
            if best is None or val < best[0]: best = (val, d, G)
        lim = Fr(sum(comb(p - 1 - i, h - j) * comb(i, j) * comb(i, j - 1) for j in range(1, h + 1)), t * D)
        need(best[0] <= lim, "Lemma B: some unused colour has few collisions")
        S.remove(best[1]); chosen.append(best[1]); G = best[2]
        F = [G[0]] + [[x + y for x, y in zip(G[j], F[j - 1])] for j in range(1, h + 1)]
    need(sum(F[h]) == N * t ** (p + 1 - h), "Lemma B: sum")
    if p <= 6:                                                          # the same function word by word
        tot = [0] * n
        for X in itertools.combinations(range(1, p + 1), h):
            f = T(nb, d0, e)
            for i in range(1, p + 1):
                if i not in X: f = T(nb, chosen[i], f)
            tot = [x + y for x, y in zip(tot, f)]
        need(tot == F[h], "Lemma B: recursion equals the sum over words")
    lhs = Fr(t * dot(F[h], F[h]), (N * t ** (p + 1 - h)) ** 2)
    need(lhs <= Fr(1, N) + (Fr(1, D) if with_D else 0), "Lemma B: norm bound")
    return chosen, F[h], N, D

def lemma_c(nb, m, t, u, v, one, two, zlen, rnd):
    n, cols = len(nb[0]), list(range(m)); rnd.shuffle(cols)
    a, F, N, D = lemma_b(nb, t, u, cols, *one)
    left = [x for x in cols if x not in a]
    b, G, M, E = lemma_b(nb, t, v, left, *two)
    left = [x for x in left if x not in b]
    need(len(left) >= zlen, "Lemma C: size")
    al = Fr(n * dot(F, F), (N * t ** (one[0] + 1 - one[1])) ** 2) - 1
    be = Fr(n * dot(G, G), (M * t ** (two[0] + 1 - two[1])) ** 2) - 1
    need(al <= Fr(n, t) * (Fr(1, N) + Fr(1, D)) - 1 and be <= Fr(n, t) * (Fr(1, M) + Fr(1, E)) - 1, "Lemma C: alpha, beta")
    for z in left[:zlen]: F = T(nb, z, F)
    val = Fr(n * dot(F, G), N * M * t ** (one[0] + 1 - one[1] + zlen + two[0] + 1 - two[1]))
    need(val >= 1 or (1 - val) ** 2 <= al * be, "Lemma C: Cauchy-Schwarz")

def main():
    print("1. parameters")
    ms = [2 ** 16, 2 ** 16 + 1, 70000, 99999] + [2 ** k + d for k in range(17, 41) for d in (-1, 0, 1)] + [10 ** 15, 10 ** 24, 10 ** 60]
    for m in ms:
        for case in (1, 2, 3): parameters(m, case)
        old_theorem(m)
    must_fail(lambda: parameters(2 ** 12, 1), "m = 2^12", "parameters: (4)")
    print("2. identity")
    for p in range(1, 41):
        for h in range(1, p + 1): identity(p, h)
    print("3. colour budget")
    rnd = random.Random(8112)
    top = 0
    for case, spare in ((1, 3), (2, 4), (3, 32)):
        for _ in range(12): top = max(top, budget(2 ** 16, case, spare, rnd))
    top = max(top, budget(2 ** 16, 3, 32, rnd, short=False))
    print("   up to %d long ears with 2^16 colours" % top)
    must_fail(lambda: budget(2 ** 16, 1, 2, rnd), "two spare colours in case (i)", "budget: no colours left for z")
    print("4. Lemmas B and C on small colourings")
    C = [("cyclic 12x4", cyclic(12, 4, 1), 12, 4), ("cyclic 16x4", cyclic(16, 4, 2), 16, 4), ("cyclic 9x6", cyclic(9, 6, 3), 9, 6),
         ("blocks 8x8", blocks(3, 8), 8, 8), ("blocks 16x16", blocks(4, 16), 16, 16)]
    for name, c, m, t in C:
        balanced(c, m, t); nb = nbrs(c, m); n = len(c)
        for _ in range(3):
            u, v = rnd.randrange(n), rnd.randrange(n)
            S = list(range(m)); rnd.shuffle(S)
            for p, h in ((2, 1), (3, 3), (4, 2), (5, 3), (6, 3)) + (((8, 4),) if m >= 12 else ()):
                lemma_b(nb, t, u, S, p, h)
                lemma_b(nb, t, u, S[:p + 1], p, h)
            for w in (u, v):
                lemma_c(nb, m, t, u, w, (3, 2), (2, 1), 1, rnd)
                if m >= 12: lemma_c(nb, m, t, u, w, (4, 2), (4, 2), 2, rnd)
    c = cyclic(12, 4, 1); c[0][1] = c[1][0] = (c[0][1] + 1) % 12
    must_fail(lambda: balanced(c, 12, 4), "one recoloured edge", "balance: degrees")
    nb = nbrs(blocks(4, 16), 16)          # with colours 0..7 all walks stay in one half of the vertices
    must_fail(lambda: lemma_b(nb, 16, 0, list(range(8)), 7, 3, with_D=False), "Lemma B without the term 1/D", "Lemma B: norm bound")
    for k in sorted(counts): print("  %-12s %d checks" % (k, counts[k]))
    print("ALL EXACT CHECKS PASSED (%.0f s)" % (time.time() - START))

if __name__ == "__main__":
    try:
        main()
    except Failure as e:
        print("FAILED:", e); sys.exit(1)
