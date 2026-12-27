# Erdős problem 811, second note: almost linearly many cycles with three spare edges

Problem 811 asks for which graphs H with m edges every balanced m-colouring of a large K_n contains a rainbow copy of H (balanced: each vertex sees each colour equally often).

**Result.** Let m ≥ 2¹⁶. Let H have m edges and a non-empty 2-core C. An *ear* is a path of C (possibly closed) between branch vertices, with inner vertices of degree 2; a component of C that is a cycle counts as one closed ear. If every ear has at least 12⌈log₂ m⌉ + 6 edges, H has the property as soon as one of these holds:

* at least 3 edges lie outside C and some ear has at least 6m^{2/3} edges;
* at least 4 edges lie outside C and some ear has at least 6√m edges;
* at least 2⌈log₂ m⌉ edges lie outside C.

Some shorter ears are allowed too (at most √m/8 of length 1 or 2, and at most m/10 edges in the others). The number of independent cycles can be of order m/log m.

It is a partial result. It extends [our first note on #811](https://github.com/palmentropyc/erdos-811), where the number of cycles had to be below a multiple of m^{1/5}. Graphs with fewer than three edges outside the 2-core, for example a cycle alone, are not covered.

* `PROOF.md`: statement, earlier results with links, complete proof by hand, limits. It can be read without the first note.
* `check_exact.py`: exact tests of the inequalities, of the lemmas on small colourings and of the colour budget, with four controls that must be rejected (standard library only).
* `run_all.sh`: runs it twice, with and without `-O` (a few seconds). `PY=/path/to/python3 sh run_all.sh` selects the interpreter.
* `NOTES.md`: doubts, sources, searches, errors made.

The program is a test. The proof does not depend on it.

**Credits.** The colour operators and the lemma that adds pendant edges are from 6l5uar. The method of skipped colours, the closing product and the count for short ears are from submission e4886h (ToskElCalcetin), which has the case of one cycle. The scheme for several ears is from our first note. New here is the lemma for any number of skipped colours
and the budget that follows from it.

**Use of AI.** Claude Opus 5.6 in Claude Code wrote the proof, the program and the text at the request of Daniel Seijo. No human mathematician has checked it.
