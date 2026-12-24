# Test vectors for the unaided Moulin engine

These files define the expected behaviour of the unaided Moulin engine. Names and symbols match the [protocol](../../../../specs/moulin-unaided.md) and the [engine](../../../../specs/moulin-unaided-engine.md) specifications. The folder has these files:

- `engine.txt`: individual functions, each run on one input;
- `engine-run.txt`: an engine run between two parties, and `engine-run-long.txt`, which repeats that run in long sessions;
- `engine-carried.txt`: three parties through rounds 1 to 3, with products by carries.

The tests compare the implementation's output with these files. When `WRITE_VECTORS=1` is set, they write the files anew.

## File format

A line carries a name and a value. Long values are written as their length in bytes and their SHA3-256 hash.

Values mod P, residues and fields appear in their wire encoding. A value modulo a product of primes appears as a sequence of vectors, one for each prime, in the order of the primes. *Words* are signed integers of 8 bytes and *triples* are signed integers of 24 bytes, both little-endian.

## engine.txt

Each input is read off a *tape*. For a given name, the tape is SHAKE256 applied to a zero byte, the string "moulin vectors " and that name. These samplers read from a tape:

- U(name, b) takes the low b bits out of each 8 bytes;
- S(name, b) subtracts 2^b from U(name, b + 1);
- P(name) gets values mod P by rejection;
- R(name, Q) takes the primes of Q in turn and draws n residues by rejection for each.

R reads all its primes from the one tape of its name. An input reads its tape from the beginning and consists of n = 16,384 values, except where a count is given.

| Lines | Input | Value |
|-|-|-|
| slots; unslot | S(element, 50); P(weights) | slots mod P; Unslot as words |
| top bits b | x = R(x, Q1) in [0, Q1), b = 45 and 51 | round(2^b x/Q1) mod 2^b as words |
| decode | sums U(sums, 46) of 3 parties | the decoded slots |
| cut k; uncut k | x = R(x, Q2) | the field round(x/2^k); 2^k times its values mod Q2 |
| over upsilon | Υ S(ko high, 44) + S(ko low, 58) mod Q2 | the quotients by Υ as words |
| over theta | R(x, Q3), centred | the quotients by Θ as words |
| near | R(x, Q1) centred, and P(y) | near(x, y) as triples |
| crs … | the seed is the first 64 bytes of tape "string" | the element; a matrix (ae, w) goes prime by prime over all its entries; w 2 is V_2 under the seed, w 2 keygen is V_2 with no seed |
| pair j j' at place i | sk = S(sk, 5), lk = S(lk, 43), ms = S(omega, 44), ct_k = R(ct k, Q1) | ds(sk, lk) mod Q1, plus dp at place 0 |
| own product | S(phase 0, 48), S(phase 1, 48) | their product as triples |
| projection ι | toss 1; ym_ι = S(ym ι, 59, 15, 15) of 256 values; lists S(v 1, 48), S(v 2, 5), S(v 3, 5) of 2n, 4n and 45,056 values | the field of ym_ι + Π_ι v_ι |
| link c | tosses 1 and 2, the same ym and lists | mp_c, without gm |
| challenge; times v 1 | toss 3 | ch; ch times both elements of v 1 as words |
| draw … | dk is the first 64 bytes of tape "draw", and the name is x | first values: 16 of small with number 0; 5 of each of nz to lg with number 1; n of pm (triples) with 2; 9 of the key interval with 4; 9 of the lane interval with 5; n uniform mod P with 6; n residues mod Q1 with 8; all 24 of lm under its own names |

For a toss, the sid is the first 64 bytes of tape "rid" and the total is the first 64 bytes of tape "sum". In order, the lines kd, dr, masks and wide give Chain(13; 3a_13), Chain(15; 2a_15), Chain(3) and Chain(13).

## engine-run.txt

Two parties, with indices 1 and 2, run the engine without a CRS seed. In this file the tape of a name is SHAKE256 of the name alone, and each line also gives the first 16 bytes of its value. The run is set up as follows.

- Layout: three ciphertexts; the pairs (0, 1), (1, 2) and (2, 2); and the opened slots 5 to 99 and 200 to 299 of pair 2.
- Keys: at place i, dk is the first 64 bytes of tape "upload i", "key i", "multiply i" or "commit i".
- Pad: the pad on Ko reads tape "pad", one prime after another. Place 0 adds it and place 1 subtracts it.
- Tosses: sid is 64 bytes of 7, and the total of toss ι is 64 bytes of ι.
- Program: after round 3 the run opens, with no pad, slot 3 of ciphertext 0, slot 4 of ciphertext 1, slot 9 of pair 0, slot 1 of pair 1 and slot 150 of pair 2.

The lines give the shares of the ciphertext slots at each place; each field sent by each place, numbered within its step; the decoded slots (0: opened; 1 and 2: those for places 0 and 1); and the five opened values. Both parties pass the final check.

`engine-run-long.txt` contains the same run under the constants of [long sessions](../../../../specs/moulin-block.md#3-the-engine). Its lines depend on ym_1, lg and the bits of pr_1, its last line on the form of pm in long sessions, and none on m_L or a higher pb_1.

## engine-carried.txt

Three parties, with indices 1, 2 and 3, run rounds 1 to 3 in the form of [section 4.4](../../../../specs/moulin-unaided-engine.md#44-multiply-by-carries-optional), using the layout, keys and toss 1 of `engine-run.txt` and no pad on Ko. Tapes and the line format are as in `engine-run.txt`.

For each place, the lines give the digits (field 0, without the shares of opened slots), the projections, and the slots ps of all pairs, taken before step 5 sets the opened slots to zero. The lines *digits of T* pack floor(T x/Q1) for n values x, each formed from 32 bytes of tape "x", read little-endian and reduced mod Q1. The lines *slots of T* give the slots of Q1 times these digits. The unit test runs under the feature `carries`.

## Coverage of pm, m_L and pb_1

In a run the mask pm either cancels or is hidden by rounding, so the last lines of the files record it separately. Place 0 multiplies the pairs (0, 1), (0, 2) and (0, 3), with no opened slot, on zero secrets, phases and ms, with dk from tape "mask 0". Ciphertext 0 is 1, and step i is +s if 3 divides i and −s otherwise.

- In `engine-run.txt` and `engine-run-long.txt` there are two parties, and ciphertext 1 + p is P (floor(Q1/2^(b+1)) + step) minus near(pm, hm) of pair p, for s = 2. The line *products at the edge* is the field sent by place 0, and *mask of pair 2* is pm of this pair as triples.
- In `engine-carried.txt` there are three parties, and ciphertext 1 + p is floor(Q1/6) + step minus pm, for s = 3. The lines *digits at the edge* are the digits sent by place 0.

No vector file covers m_L or a higher pb_1; unit tests check the edges of [m_L](../src/engine/lattice/tests.rs) and of [pb_1](../src/engine/project.rs), and the proofs of [the engine](../../../../proofs/moulin-unaided-engine.md#3-tools) and of [long sessions](../../../../proofs/block-sessions.md#3-the-engines-lemmas-for-a-block) use these values.
