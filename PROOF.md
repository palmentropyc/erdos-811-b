# Erdős problem 811: sparse graphs whose number of cycles is almost linear in the number of edges

## Statement

A colouring of the edges of K_n, n = mt+1, with m colours is **balanced** if every vertex sees exactly t edges of each colour. *Rainbow* means that all edges have different colours. A graph H
with m edges has the **property of #811** if for all large n ≡ 1 (mod m) every balanced m-colouring of K_n contains a rainbow copy of H. Problem 811 (Erdős, Pyber, Tuza) asks which graphs have it.

Let C be a finite simple graph with minimum degree at least 2. Let B contain its vertices of degree at least 3 and one vertex of each component that is a cycle. Then C is a union of **ears**: paths, possibly
closed, with both ends in B and inner vertices of degree 2 outside B. The number of ears is at least the cyclomatic number e(C) − v(C) + (number of components), and at most three times that number.

Put J = ⌈log₂ m⌉ and λ = 12J + 6. An ear with ℓ edges is *tiny* if ℓ ≤ 2, *short* if 3 ≤ ℓ < λ and *long* if ℓ ≥ λ.

**Theorem 1.** Let m ≥ 2¹⁶ and t ≥ 8m³. Let C have minimum degree at least 2, at most √m/8 tiny ears, and short ears with together at most m/10 edges. There is no condition on the number of long ears.
Suppose that one of the following holds:

* (i) e(C) ≤ m − 3 and some ear has at least 6m^{2/3} edges;
* (ii) e(C) ≤ m − 4 and some ear has at least 6√m edges;
* (iii) e(C) ≤ m − 2⌈log₂ m⌉.

Then every balanced m-colouring of K_{mt+1} contains a rainbow C, and at least c·n^{v(C)} of them, where c > 0 depends only on m and C.

**Corollary 2.** Let H be a graph with m ≥ 2¹⁶ edges whose 2-core C is not empty and satisfies the conditions on tiny and short ears. If at least 3 edges of H are outside C and some ear of C has at least 6m^{2/3} edges, or at least 4 edges
are outside C and some ear has at least 6√m edges, or at least 2⌈log₂ m⌉ edges are outside C, then H has the property of #811.

*Example.* Take any multigraph with minimum degree at least 3 (loops are allowed) and replace every edge by a path with at least 12⌈log₂ m⌉ + 6 edges, one of them with at least 6m^{2/3} edges. Add at least three pendant edges, so that there are m ≥ 2¹⁶ edges in total.
The result has the property. The number of independent cycles can be of order m/log m. Disjoint unions of long cycles are covered in the same way.

## What was known

* [6l5uar, Paper II](https://github.com/6l5uar/erdos-811/blob/main/paper/erdos811_general_theory.tex), Theorem "Reverse-Markov Long-Ear": if all ears have length at least 3, m ≥ 2e(C) − 2 colours force a rainbow C. For special families it needs fewer:
  r disjoint copies of a fixed unicyclic graph with k edges for m ≥ kr + O_k(√(r ln r)).
* [Submission e4886h](https://erdosproblemaday.com/submission/e4886h) (ToskElCalcetin): one cycle C_k, k ≥ 1200, m ≥ k + 3.
* [Submission zchxfg](https://erdosproblemaday.com/submission/zchxfg) (Javi Lopez; Lean proofs): r disjoint triangles, m ≥ 3r + 36, and r disjoint copies of K_{2,q}, m ≥ (2r + 35)q, r large. So for such special families the cyclomatic number may already be linear in m.
* [Our first note](https://github.com/palmentropyc/erdos-811): m ≥ e(C) + 3 is enough if the cyclomatic number r satisfies m ≥ 2000(3r − 2)⁵, so for r up to about m^{1/5}/14.

**What is new here.** The bound for r goes from order m^{1/5} to order m/log m, for arbitrary graphs with long ears, still with three spare colours if one ear has at least 6m^{2/3} edges. For m ≥ 2¹⁶ Theorem 1 contains the theorem of the first note: with q = 3r − 2 ≤ (m/2000)^{1/5} ears the conditions on tiny and short ears hold,
and either e(C) < m/2 and (iii) applies, or some ear has at least m/(2q) ≥ 6m^{2/3} edges and (i) applies.
The scheme (operators of 6l5uar, skipped colours and closing product of e4886h, reservations that are given back) is that of the first note. The new point is Lemma B below for a general number J of skipped colours. With J ≈ log₂ m an ear needs only
4J + 2 reserved colours instead of a power of m, and the 2J colours that it skips are paid by the length of an ear that is treated later.

## Proof

### Operators

Fix a balanced m-colouring c of K_n, n = mt+1. For a colour a and f: V → ℝ let (T_a f)(y) = (1/t) Σ f(x) over the t vertices x with c(xy) = a. For f ≥ 0:

1. T_a is symmetric, keeps Σf, does not increase max f, and does not increase ‖f‖₂ (Cauchy–Schwarz).
2. Σ_{a∈S} T_a f(y) ≤ (Σf)/t for each set S of colours, since different colours use different x.

For a word w = (a₁,…,a_ℓ) and a vertex u put f_{u,w} = T_{a_ℓ}⋯T_{a_1} δ_u. Its sum is 1, and t^ℓ f_{u,w}(v) is the number of walks from u to v whose edges have the colours a₁,…,a_ℓ in this order.

**Lemma A** (first note; adapted from Lemma 1 of e4886h). Let w have ℓ ≥ 3 different colours, let u, v be vertices (u = v is allowed), let Φ be a set of φ vertices that contains u and v, with φ + ℓ − 1 ≤ m, and let t ≥ 8m³. If f_{u,w}(v) ≥ 0.07/n, then at least 0.007·t^{ℓ−1}/m walks from u to v with colours w have
inner vertices that are different and outside Φ.

*Proof.* Walks whose i-th inner vertex is a given x: at most t^{i−1} choices before it and t^{ℓ−1−i} after it, together t^{ℓ−2}. Walks whose inner vertices i < i′ coincide: at most t^{i′−1}·t^{ℓ−1−i′} = t^{ℓ−2}. So at most ((ℓ−1)φ + (ℓ−1)(ℓ−2)/2)·t^{ℓ−2} ≤ ½(φ+ℓ−1)² t^{ℓ−2} ≤ ½m² t^{ℓ−2} walks are bad.
There are at least 0.07 t^ℓ/n ≥ 0.0698 t^{ℓ−1}/m walks, and ½m²/t ≤ 0.0625/m. ∎

**Lemma B.** Let u be a vertex, S a set of colours, 1 ≤ h ≤ p and D ≥ 1 integers with |S| ≥ D + p, and N = C(p,h). There are different d₀,…,d_p ∈ S with the following property. Let F be the sum of f_{u,w} over the N words w obtained from (d₀,d₁,…,d_p) by deleting exactly h of the letters d₁,…,d_p. Then

 t‖F‖² ≤ N²(1/N + 1/D).

*Proof.* Take any d₀. Let F_j^i be the sum over the words obtained from (d₀,…,d_i) by deleting exactly j of d₁,…,d_i. So F_j^i ≥ 0 has sum C(i,j), and F_j^{i+1} = T_d F_j^i + F_{j−1}^i with d = d_{i+1} and F_{−1}^i = 0. Put E_j^i = ‖F_j^i‖² and x_j(i) = ⟨T_d F_j^i, F_{j−1}^i⟩. By (1), E_0^i ≤ ‖T_{d₀}δ_u‖² = 1/t and
E_j^{i+1} ≤ E_j^i + E_{j−1}^i + 2x_j(i). By Pascal's rule a term added at step i+1 in row j enters the bound for E_h^p with the factor C(p−1−i, h−j). Hence

 E_h^p ≤ N/t + 2 Σ_{i<p} Σ_{1≤j≤h} C(p−1−i, h−j) x_j(i).

At step i ≤ p−1, i+1 letters are chosen, so at least D colours of S are unused. By (2), the sum of x_j(i) over the unused d is at most (C(i,j)/t)·C(i,j−1). So for some unused d the inner sum is at most (1/(tD)) Σ_j C(p−1−i, h−j) C(i,j) C(i,j−1). Take this d. It remains to see that

 2 Σ_{i<p} Σ_j C(p−1−i, h−j) C(i,j) C(i,j−1) = N² − N.

Both sides count the ordered pairs (X, X′) of different h-subsets of {1,…,p}: let i+1 be the largest element that lies in only one of the two; that one has j−1 elements in {1,…,i}, the other has j there, and both have the same h−j elements after i+1. So tE_h^p ≤ N + (N² − N)/D. ∎

(For h = 1 and h = 2 this is Lemma 2 of e4886h.)

**Lemma C (closing).** Let F be as in Lemma B for the vertex u, with p, h, N, and G as in Lemma B for the vertex v, with p′, h′, N′, and with colours different from those of F. Let z be a word of further different colours. Put α = n‖F‖²/N² − 1 and β = n‖G‖²/N′² − 1. Then for some word w₁ of F and w₂ of G the word
w = w₁ z w₂^{rev} has f_{u,w}(v) ≥ (1 − √(αβ))/n. All colours of w are different and its length is (p+1−h) + |z| + (p′+1−h′).

*Proof.* By symmetry f_{u,w}(v) = ⟨T_z f_{u,w₁}, f_{v,w₂}⟩, where T_z is the product of the operators of z. So ⟨T_zF, G⟩ is the sum of the NN′ numbers f_{u,w}(v). The functions T_zF/N − 1/n and G/N′ − 1/n have sum 0 and squared norms at most α/n and β/n. Hence ⟨T_zF, G⟩/(NN′) ≥ 1/n − √(αβ)/n. ∎

By Lemma B, α ≤ (n/t)(1/N + 1/D) − 1, and n/t = m + 1/t.

### Parameters

If C has no long ear, only Steps 1 and 3 below are needed. Otherwise call the longest ear the *last* ear and let ℓ* be its length; the other long ears are *ordinary*. Colours are reserved as follows. "Type (p,h)" means the p+1 colours of Lemma B.

* Ordinary ear: type (2J, J) at each end, together R = 4J + 2 = λ/3 colours. It skips 2J of them.
* Last ear in case (i): type (p₀, 2) at one end and type (s₀, 1) at the other, p₀ = ⌈(4m²)^{1/3}⌉ + 1, s₀ = ⌈3m^{2/3}⌉. Reserved: R* = p₀ + s₀ + 2 ≤ 4.5875m^{2/3} + 5. It skips 3.
* Last ear in case (ii): type (p₂, 2) at each end, p₂ = ⌈√(8m)⌉ + 1, so C(p₂,2) ≥ 4m. Reserved: R* = 2p₂ + 2 ≤ 2√(8m) + 6. It skips 4.
* Last ear in case (iii): as an ordinary ear, R* = 4J + 2. It skips 2J.

If (iii) and one of the others hold, use any of them. In all cases R* ≤ 4.5875m^{2/3} + 5, and

(3) ℓ* ≥ R* + 2J:

in case (i) ℓ* − R* ≥ 1.4m^{2/3} − 5; in case (ii) ℓ* − R* ≥ 0.34√m − 6; in case (iii) ℓ* ≥ 3R*. For m ≥ 2¹⁶ these are at least 2J.

Let A be the number of edges in short ears, A ≤ m/10. The tiny ears have at most √m/4 edges. As the ordinary ears have at most m − A − ℓ* edges and R is at most a third of the length of an ordinary ear, all reservations together have size at most (m − A − ℓ*)/3 + R* ≤ (m − A)/3 + (2/3)R*. Moreover (√m/4 + (2/3)R*)/m ≤ 0.077 for m ≥ 2¹⁶
(the left side with the bound for R* decreases in m). So

(4) if the colours of the tiny ears and all reservations are removed, at least 0.58m colours remain;
(5) if the colours of the short ears are removed too, at least (2/3)(m − A) − 0.077m ≥ 0.523m remain.

*Ordinary ears.* N = C(2J,J) ≥ 4^J/(2J+1) ≥ m²/(2J+1) ≥ 40m, and by (4) Lemma B can be used with D ≥ 0.58m. So α, β ≤ (m + 1/t)(1/(40m) + 1/(0.58m)) − 1 < 0.75, and 1 − √(αβ) > 0.25.

*Last ear*, reserved before the others, right after Step 1. Put μ = m^{−1/3} ≤ 0.0249; then 1/(4√m) ≤ 0.0395μ and 2/m ≤ 0.0013μ.

Case (i). For the first end D = m − √m/4 − p₀ is allowed (rounded down), and p₀/m ≤ 1.5875μ + 2/m, so m/D − 1 ≤ 1.6283μ/(1 − 0.0406) ≤ 1.698μ. As p₀(p₀−1) ≥ (4m²)^{2/3}, m/C(p₀,2) ≤ 2^{−1/3}μ ≤ 0.794μ. So α ≤ 2.5μ.
For the other end D = m − √m/4 − (p₀+1) − s₀ is allowed, (m − D)/m ≤ 4.63μ ≤ 0.1153, m/D − 1 ≤ 0.1304 and m/s₀ ≤ 1/(3μ), so β ≤ 1/(3μ) + 0.131. Hence αβ ≤ 0.8334 + 0.0082 < 0.842 and 1 − √(αβ) > 0.08.
Case (ii). D ≥ m − √m/4 − 2√(8m) − 6 ≥ 0.976m, so α, β ≤ 1/4 + 0.025 + 0.001 < 0.28. Case (iii): as for ordinary ears.

For the last ear D is rounded down to an integer. This changes 1/D by less than 2/m² and is covered by the margins; `check_exact.py` evaluates the exact numbers for many m.

### Building C

**Step 1, tiny ears.** Let C₀ consist of B and the tiny ears. It has at most √m/4 edges. Place its vertices at random, injectively. Two edges with a common vertex get the same colour with probability (t−1)/(n−2) ≤ 1/m, two disjoint edges with probability at most t/(n−3) ≤ 2/m. There are at most (√m/4)²/2 = m/32 pairs, so the
expected number of pairs of equal colour is at most 1/16, and some placement makes C₀ rainbow. From now on B is fixed.

**Step 2, reservations.** For the last ear and then for the ordinary ears, one after another, choose the reserved colours by Lemma B, for the two ends u and v of the ear. Each time S is the set of colours not used in Step 1 and not reserved before.

**Step 3, short ears** (the count is adapted from e4886h)**.** Treat them one after another. Let u, v be the ends and ℓ ≥ 3 the length. Take a word z of ℓ−3 colours that are neither used nor reserved, and let S be the set of the other colours that are neither used nor reserved, ρ = |S|. By (5), ρ ≥ 0.523m. For a, b, d ∈ S let H(a,b,d) = f_{u,zabd}(v).
Fix a and let g = Σ_{b∈S} f_{u,zab}. It has sum ρ, and g ≤ 1/t by (2). There are ρt vertices y with c(yv) ∈ S (here v itself is not counted), so

 Σ_{b,d} H = (1/t) Σ_{y: c(yv)∈S} g(y) ≥ (1/t)(ρ − (n−ρt)/t) = (2ρ − m − 1/t)/t.

The triples with a = b add at most ρ/t in total: for fixed a sum over d with (2). The same holds for a = d (fix a, sum over b with (2), then T_a does not increase the maximum) and for b = d (fix b, sum over a, then apply T_b twice). So the triples of three different colours add at least (ρ/t)(2ρ − m − 4), and one of them has
H ≥ (2ρ−m−4)/(tρ²). This increases with ρ ≤ m, so H ≥ 0.16/(tm) ≥ 0.16/n. Lemma A with Φ = all vertices used so far (B included) gives the ear.

**Step 4, long ears.** Treat the ordinary ears one after another and the last ear at the end. Consider an ear of length ℓ_i with R_i reserved colours of which it skips σ_i. We need a word z of ℓ_i − (R_i − σ_i) colours that are neither used nor reserved; this number is not negative. Finished ears have used exactly as many colours as they have edges, because the
colours that they skipped are free again. So the number of colours that are neither used nor reserved is

 m − e(C) + Σ_j (ℓ_j − R_j),

where j runs over the long ears still to be done, this one included. Every term is ≥ 0. For an ordinary ear the sum contains the terms of this ear and of the last ear, so by (3) it is at least (ℓ_i − R_i) + 2J = ℓ_i − R_i + σ_i. For the last ear it is ℓ* − R*, and m − e(C) ≥ σ, where σ is 3, 4 or 2J in the three cases. So z exists.
Lemma C gives a word w of length ℓ_i with f_{u,w}(v) ≥ 0.08/n, and Lemma A gives the ear. The skipped colours become free.

The hypothesis φ + ℓ − 1 ≤ m of Lemma A holds because v(C) ≤ e(C) ≤ m. After Step 4 we have a rainbow C. For the number of copies: at least 15/16 of the placements in Step 1 work, and for each of them every ear of length ℓ ≥ 3 can be chosen in at least 0.007·t^{ℓ−1}/m ways. This proves Theorem 1. ∎

**Proof of Corollary 2** (adding the edges outside the 2-core greedily is a lemma of 6l5uar, Paper I)**.** Take t ≥ 8m³ and a rainbow C. Add the other vertices of H in the reverse order of the deletion of vertices of degree at most 1. Each of them has at most one neighbour already placed. A colour not used yet offers t vertices at that neighbour, and fewer than t vertices are taken once t > v(H).
A vertex without placed neighbours goes anywhere. There are m colours and m edges, so all edges get different colours. ∎

## Remarks

1. *Three spare colours are the right number for counting.* If m = 2^d, d ≥ 3, all degrees of C are even and e(C) = m − 2, there are for all even t ≥ m balanced m-colourings with only O(n^{v(C)−1}) rainbow copies of C (Remark 3 of our first note; the obstruction is from the branch `v2.5-dev` of 6l5uar). So the last sentence of Theorem 1 is false with e(C) ≤ m − 2 in (i).
   This does not say that such graphs lack the property.
2. *Between (ii) and (iii).* The same proof gives: for 2 ≤ h ≤ J, 2h spare colours are enough if some ear has at least 2p + 2J + 2 edges, where p is the least integer with C(p,h) ≥ 4m, so p is of order m^{1/h} for fixed h.
3. *Limits.* Nothing is said about graphs with fewer than three edges outside the 2-core, in particular about C_k with exactly k colours, nor about graphs with 3 to 2⌈log₂ m⌉ − 1 edges outside the 2-core and no ear as long as (i) or (ii) requires, nor about graphs with more than √m/8 ears of length 1 or 2 or more than m/10 edges in short ears, for example many disjoint cycles of bounded length. The constants are not optimised.

## What is computational

Nothing in the proof depends on a computer. `check_exact.py` tests, in exact arithmetic, the inequalities of the section "Parameters" for many m, the counting identity of Lemma B, Lemmas B and C on five small balanced colourings, and the colour budget of Steps 1 to 4 with explicit sets of colours. Four controls must be rejected.
