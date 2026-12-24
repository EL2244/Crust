# Test vectors for Graupel key generation

`parts.txt` checks each step of key generation separately. The whole-run files each record a complete key generation. `tests/vectors.rs` and `tests/run.rs` compute every value and compare it with these files. The files are regenerated with:

```
WRITE_VECTORS=1 cargo test -p graupel-keygen --test vectors --test run
```

Lines, seeds and digests are defined as for [the core's vectors](../../core/vectors/README.md). All keys are test values. Party i + 1 gets three values from three seeds, and each label contains i written in decimal:

- its ML-KEM seed (d and then z of FIPS 203) from "vectors/keygen kem/i";
- its 64-byte secret from "vectors/keygen lasting/i";
- its fresh bytes from "vectors/keygen fresh/i".

## Per-step vectors

`parts.txt` lists:

- the task;
- the first 32 bytes of each stream;
- the first draws of each line of [Table 3](../../../../specs/graupel-keygen.md);
- the steps applied to those draws.

P is the engine's prime, 16,476,570,255,361. Values modulo a prime are written as their least nonnegative residues.

### Inputs

- sid, digest and key are the 64-byte seeds with those names. short is the first half of key.
- For k from 1 to 12, value k of the coin is -k^3 modulo P. This coin replaces each of the four coins.
- The task names the committee 2 of 3, of order 0.
- The inputs to the part of a pair key are:
  - the secret short;
  - sender 2 and receiver 1;
  - digest instead of the committee's hash;
  - the ciphertexts "low" and "high".
- The three streams of a coin have as inputs sid and the number 3.
- The streams of a point and of Encrypt use:
  - the key short;
  - sid;
  - sender 1 and receiver 3;
  - digest.

### Draws

Every draw is keyed with key. The draws are:

- the masks: the first 2,816 draws of line 1;
- the noise of gamma: the 128 draws of line 2;
- the further masks: draws of line 3 (groups 0 and 51), of lines 4 and 5, and of line 6 (claim 0, before step 23.2);
- the errors: those of line 7 at place 5, with 61,440 values, and those of line 8 at place 30.

### Inputs to the steps

The steps have the masks as their inputs.

- The first 128 masks stand for two inputs:
  - an uploader's masks on a, for the gamma share and for the tie with that share;
  - the opened values on a, for gamma opened.
- The values n of claim 0 are the first 18 masks. The file derives from them:
  - joined digits, the sum of 3^k n_k modulo the claim's prime;
  - moves, the amount that step 23.2 adds to each value.
- All 2,816 masks are the masks on s, for part of t, under the matrix A of the line rho. This part is the public key's t, and the public key is given as a digest.

### Claims, groups and projections

Each claim is written as prime/digits. Groups are listed as group/quarter, row by row in the table's order. A row of the large ring has quarter 0.

The matrix Pi and the claims read their streams on sid and the coin. The lines projected errors, projected tie and projected values come from applying Pi to three inputs, in this order:

- the errors of row 5;
- the tie's vector;
- the masks modulo P.

The raised values are the projected errors, each with a mask of 7, in the form in which a long group sends them.

The digit sums are those of claim 0 on the masks modulo P, with no value n. Place i (counted from 0) has weight i^3 modulo the claim's prime.

For the listed values, the words floor((2,654,435,761 i mod 2^32)/32), for i below 92,520, stand for the sum of points, in the order of a point.

### Printed values

For draws and for vectors, a line prints the first four values, except in these cases:

- errors show 16 and 8 values;
- projected errors and raised values show 8;
- claims, groups, moves, digit sums and listed values appear without truncation.

### Independent check

[A Python program](../reference/check.py) recomputes each line (`bash check.sh reference graupel-keygen`). It is a second implementation of the specifications and the READMEs. Where a text allowed two readings, `parts.txt` settled the choice, and the text states that reading. Run in the program's folder, `python3 check.py ../vectors/parts.txt --changes` applies deliberate changes, and under each of them some line fails.

### What the per-step vectors omit

Nothing in `parts.txt` shows:

- how a point is read from its stream, dealt or packed;
- the rows of the table;
- the weights and totals of claims on rows and on t;
- the weights of forms;
- which coin goes with which stream;
- the derivation of keys;
- a bound;
- the order of fields in a message;
- the line and number under which the code draws each mask (the test names these itself);
- the rule for halves;
- the centring in step 23.2;
- the far ends of the two tables;
- the widths of seed groups, tie and sums.

Most of these bytes appear in the complete runs.

Unit tests exercise:

- the bounds, since an honest run also passes under a wider bound;
- the rule for halves;
- the table of errors;
- the order by receiver in an uploader's message;
- both orders in which the coordinator forwards points ([src/coordinator.rs](../src/coordinator.rs)).

Both complete runs have N - T = 1, and neither shows any order among points.

## Complete key generations

The other files hold one key generation of order 0 each, with:

- the committee's hash;
- the digest of each message in each round;
- the group key;
- the stored shares with their marks.

This crate wrote them. No second program has reproduced them.

- In `lattice.txt` the protocol runs at 2 of 3 on the lattice engine.
- In `plain.txt` the protocol runs at 3 of 4 on the plain engine of the tests, which hides nothing. Rounds 4 to 17 and 23 to 32 have the same form on both engines.
