# Code for the quantum reductions for a shielded ledger

These programs go with [Quantum reductions for a shielded ledger without recursion](../../../notes/quantum-proofs/quantum-ledger-reductions.md) and its supplements, whose sections are numbered with an S. Each `NAME.out` is the output of `NAME.py`. In the code, a *form* is a transaction, *coins* are challenges, and a *cut* hash is a truncated one.

## toys

These check the lemmas on tiny state spaces, by exact linear algebra with numpy and scipy. They test the inequalities, and say nothing of the constants at real sizes. Most also run *controls*, which drop one ingredient to see whether the inequality then fails. `bash run.sh` rewrites all the outputs.

| Program | What it checks |
| --- | --- |
| `commutator.py` | Lemma 1, by the exact norm on one name cell. Lines marked `VIOLATES` are the control, which counts several lookups at a place as one |
| `forks.py` | The identity and the sums of Lemma 3, on small random provers |
| `read.py` | Lemma 8 and its variant in Section S4. The lines `offset reads a` are a control, in which the offset depends on the challenge |
| `cover.py` | Lemma 9, on an IOP with three columns. Of its controls, only dropping the read (`noE`) breaks the inequality on these instances. Controls like the other two do fail in `read.py`, as `unpinched` and `rank1` |
| `cut_amplify.py`, `amplify_tries.py` | Lemmas 10 and 11, and repeated tries of Amp |
| `entry.py` | That Cut and Amp pick out one false transaction among many true ones |
| `main_term_once.py` | The operator inequality behind Corollary Q′ |
| `key_decider.py` | The key search of Lemma 16(c), and the first step of Theorem D |
| `key_finders.py` | Lemma 17. This one is a classical ledger, whose hash is a table with planted collisions |

## models/pins-ledger

This is an executable model of the ledger with pins, with ideal proofs, signatures and encryption. `bash run.sh` runs it.

- `ledger.py` runs attacks on our ledger, each with and without the check that should stop it, and random walks by honest and malicious parties.
- `some_word.py` shrinks seeds to 7 bits, so that an attacker can try them all, and tests the counting argument of Lemma 15.
- `hit.py` truncates note commitments to 2 bytes, and spends a second opening of one at a higher value. Val refuses the transaction, and the collision is found.
- `pin_rows.py` checks the constraints that compute a pin and a masked value.

## readings

`python3 tables.py` prints the sizes in Table 1, the errors and proof bodies in Table 3, all of Table 5, and the figures for the key search in Section 6. It uses [the shared library](../../shared/ledger-readings/), as do the scripts of the supplements, where `digits.py` prints Table 4.

`python3 other_terms.py` prints single terms that Sections 5 to 7 value: the KEM's term and the last term of $\varepsilon_u$, the collision in a note commitment with the weight of the guess, the depths of the two key searches, and the queries that an exact simulation of the oracles covers.

`python3 lean_choice.py` values the bound with pins at the free parameters of `supply_figure` in [Lean](../../../lean/quantum-proofs/quantum-ledger-reductions/); at those of `base_thresholds` it shows that the term of Find alone exceeds 1.

`python3 varying_fill.py` works out the on-chain bytes per payment for blocks of 910, for blocks of 75, and for blocks whose count of payments varies around a mean of 910. It looks up the measured sizes of block proofs in [the data files](../../shared/flat-oracles/). Between them it interpolates or, for the second figure, takes the next larger size.
