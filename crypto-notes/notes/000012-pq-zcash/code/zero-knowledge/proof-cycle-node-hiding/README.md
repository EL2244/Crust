# Code for what one recursive step hides

These programs go with [What one recursive step of a hash-based proof hides](../../../notes/zero-knowledge/proof-cycle-node-hiding.md) and [its supplement](../../../notes/zero-knowledge/proof-cycle-node-completeness.md). Each has its output beside it, in a `.out` file.

**`bounds.py`** computes the hiding bounds, the probabilities of stopping, what masking costs in words and table blocks, and the cost of the generic searches in Section 7. It reads the circuits' free blocks from [the counts of the prototype](../../shared/recursive-proof/circuits-seeded.out). Run it with `python3 bounds.py`.

**`span_and_pads.py`** checks the spans of Lemma 4 and the padded point of Lemma 8 exactly, by enumeration over small fields. Its three controls show that the point can be far from uniform if the mixing matrix is zero, if the hash may read that matrix, or if the pads are left out. Run it with `python3 span_and_pads.py`.

**`masked_view.cc`** checks Theorem 6 on a toy version of the masked proof, with 8-bit words and random circuits. At fixed challenges, and after a public change of variables, the view is uniform on an affine space. So the program can compare the views of two tables exactly, by computing ranks.

    g++ -O2 -o masked_view masked_view.cc
    for job in $(seq 0 10); do ./masked_view $job; done

- Jobs 0 to 5 use good challenges. In all 84 runs the two distributions are equal, and have the dimension that Theorem 6 predicts (printed as `free`). A second argument cuts the view off after $E_2$.
- Jobs 6 and 7 leave out masks or reuse a pad. The distributions differ, except where the remaining masks can stand in for the missing ones.
- Jobs 8 and 9 use challenges at which the prover stops. The whole views often differ, while the prefixes that Proposition 7 keeps are equal.
- Job 10 uses tables that do not satisfy the circuit, and circuits that read the zone. The identity of Lemma 5 fails in each.

**`prototype/`** tests [the prototype](../../shared/recursive-proof/) on the sixteen circuits of the 81 kB variant. It takes its inputs from the steps of a test chain, and builds the prover with the feature `feed`, which lets a test choose the challenges. It needs what the prototype needs.

    export RUSTFLAGS="-C target-cpu=native"
    sh prototype/run.sh DIR

This lays out the circuits in `DIR` (about 1 GB) and writes the four outputs, in about an hour of core time. All randomness comes from fixed seeds, and the AVX-512 and AVX2 builds write the same files.

- `view.out`: the view steered to random targets (Theorem 6), the stops, and what leaks past a stop.
- `tables.out`: the assumptions (Z), (S) and (C), the facts (G1) to (G4), and the prover's test of its table.
- `seeds.out`: steps replayed with some strings repeated (Theorem 11), and a fault under repeated masks.
- `branch.out`: the circuits laid out again around a planted constant, and the simulator (Theorem 12).

The command `hiding-tests steps DIR NEW` writes one step of each masked circuit for [the checks in Lean](../../../lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/).
