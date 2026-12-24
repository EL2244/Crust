# Test vectors

These known-answer tests are meant for implementations of sections 3 through 9 of [SPEC.md](../writeup/SPEC.md), from which all names of functions, constants and values below are taken. Besides results, they record intermediate values, so that a discrepancy can be traced to the step that causes it. `ref/gen_vectors.py` generates them from the specification and params/suites.json; given `--check`, it compares its output with the stored files.

## Files

- `primitives.json` covers the primitives that do not depend on the suite, using the specification's p.
- `SUITE.json`, with a separate file per suite (P192T, V192, V192T and B192), covers the primitives over that suite's modulus q and its ladders (the parameters of the Gaussian samplers). It also has a `key` whose first attempt restarts, `more_keys`, and `sessions` under `key`. The field `blind.attempts` traces every attempt; restarts of Blind are in edge.json.
- `bin/` holds pk and request 0 of V192, the files named in edge.json, and the `crafted` messages of V192.json (under its `key`). The crafted messages have consistent transcripts, leaving a single check to determine the `verdict`; two of them are accepted.
- `fips202/` and `fips180/` hold NIST's vectors for SHAKE256 and SHA-256.
- `cases.txt` applies to this implementation only. It stores a hash of the results of each case of tools/cosim, as the Rust code produces them on a 64-bit machine.

A negative case modifies a valid object (pk, sk, or the request or response of session 0), either by XORing `xor` in at byte `offset`, or by dropping `drop_last` bytes and adding `append`. Every negative case MUST be rejected, and so MUST request 0 under `wrong_tag`. A modified or crafted pk is validated with no expected kid (key identifier), and every modified response is sent to a freshly rebuilt state of session 0; otherwise the kid comparison or the single-use rule for states rejects the case before it reaches the checks under test. The field `first_failure` is informative.

## Formats

- Byte strings are in hex. A `tag` in the primitives is a domain word, LE64(tg). Integers above 2^53, and many smaller ones, are decimal strings, while `frac_0` and the Coset inputs `c` are 128-bit integers in hex, most significant digit first. The value none is written `null`.
- An integer array is digested as SHA-256 over its entries, flattened the way the specification flattens it and each encoded as 8 bytes little-endian two's complement; `first` holds its first 8 entries. The digest of a byte string is its SHA-256. Lists over F_p (gamma, blind, slot_z) are digested as concatenated enc().
- Arrays hold signed integers for S, E, Pr, Pu, Pv, kt (embedded in R), w, beta, r, e0, y_a, z_a, phi, tag_lift (in R_d), and the values cent() for s_0, s_1. They hold elements of 0..q for A, B, U, V (NTT domain), W, a, delta.
- `a` is plane-major in the client proof, with shape (e, nr k). The key proof gives `a` the shape (nrep, nr k) and `delta` the shape (nrep, pair, k), with the pairs of part 1 first, in ascending order. `h` is h_0, h_1, .. (only h_0, h_1 for an attempt that restarts in round 1).

## Rare branches

`edge.json` is written by `ref/gen_edge.py` and reaches branches almost never taken with SHAKE256 and the real bounds. Cases with `params` or `oracle` describe test settings, which are not suites; pd and every other constant keep their values.

- `params` replaces bounds, using the names from params/suites.json: `t1_sq` (T_0^2), `t2_sq` (T_1^2), `b_sq` (Bd^2), `w_sq` (Wd^2), `lc_sq` (CL^2), `fh_sq` (Fh2), `pk.tg2`, `pk.groups.G.f2`, `pk.groups.G.bd.C` (entry C of bd).
- `oracle` gives rules that alter outputs of SHAKE256 while the case runs. A later rule takes precedence over an earlier one. Grind reads the same streams.
  - `{hash, out}`: the input `hash` (shorter than 136 bytes) gets `out` as its first 96 output bytes; other inputs are unaffected.
  - `{tag, [seed], [sid], from, [to], [period], words}`: every Stream with this LE64(tg) (and with this seed and sid, when they are given) has words[u] as word i whenever from <= i < to (unbounded if `to` is absent) and u = (i - from) mod period < len(words). The period defaults to len(words); with `words: null` the real words from..to are restored.
- The key (pk, sk) and session 0 (request, state) come from SUITE.json and are generated and loaded without overrides. A byte string is hex or `{byte, len}`. The fields `offset` and `xor` modify pk, its short form or the request as above.
- `op` is one of `session` (Blind, BlindEvaluate, Finalize; `outputs` is the digest of their concatenation), `blind_evaluate` (request 0 or `file`), `finalize` (state 0), `evaluate` (sk, or load `ek`), `verify` (the test of `output` under sk), `derive`, `load_short` (the short form of pk under the trusted `kid`, cut or extended with zeros by `grow` bytes), `tag_lift`, `keygen` (ValidateKey and loading sk then succeed under the same overrides), `validate`, `load_sk`.
- `expect` holds the result or `error`. The fields `why`, `restarts` (a list, or counts) and `try` are informative. `only_failure` records that the generator checked that the case is accepted when that one test is omitted. `slow` marks cases where 2^32 nonces are tried.
- `given_words` runs samplers on given stream words. Gauss reads `pool_word` 32 times before reading `later_words` repeatedly; Coset uses lad_beta and kappa_beta.

## Branch coverage

| SPEC | branch | vector |
|---|---|---|
| 3.1, 3.2 | length not a multiple of 8; missing words; padding bit; value >= q; enc >= p | negatives, Unpack_fail, enc, crafted; edge (ek, finalize) |
| 3.3 | Unif: 255 and 256 rejections | Unif_words; edge, for A, both provers' coins, Ch(0,0), Ch(2,0), r_j, as prover, verifier and loader |
| 3.3 | Query: grinding fails; nonce >= 2^32 with a passing word; repeats; 255 and 256 repeats | crafted; edge; Query_small, edge; edge |
| 3.3 | Grind: least nonce; nonce 2^32 - 1; none | sessions; edge (slow); edge (slow, both provers) |
| 4 | Lift on both sides of p/2; Compress ties; T | primitives |
| 5 | Base: thresholds, pool, pool used up | Base_words; edge (inside every Gauss call of Blind; largest outputs) |
| 5 | Coset: v_i = fr and fr - 1, sign of c, rounding; Shuffle at index boundaries | given_words |
| 6.4 | prover: norm equal to and above T^2; z at both ends of its range and one beyond | edge (no range case where the mask alone cannot reach the end of the range; key: V192) |
| 6.4 | verifier: norm equal to and above T^2; a norm of 2^64 | crafted, edge |
| 6.5 | paired and unpaired nodes at every level; longest proof; root; words left over | sessions, negatives; edge |
| 7.2, 7.3 | r_j = 0, 1 (restart, reject) and values next to them; final check | edge; crafted |
| 8.1 | (K1): each value at 0, -1, 2^b - 1, 2^b | edge |
| 8.4 | hs(Q), norm, root | crafted, negatives, edge |
| 9.1 | next a after Unif, (K1), (K2), restart; (K2) with equality; a = 255; KeyGenError; k_0 = 0 | keys, edge |
| 9.1 | loading sk: header, length, kid, (K2), Unif; ek: header, length, k_b >= p | sk_negative, edge |
| 9.1 | derived seed; master of 0, Nh - 1, Nh and Nh + 1 bytes | derive_seed; edge |
| 9.2 | header, body, A, proof; short key: header, length, kid | key_negative, edge; edge |
| 9.3 | lengths 65534 and 65535; tag with tau = 1; TagLift at Fh2, at try 63, failure; x = 0; h = 0; short last chunk | evaluate, sessions, edge |
| 9.4 | number of inputs; gamma_j = 0 (main, dummy, last slot; w = t); step 6 for each norm; attempt 31; BlindError | edge (no vector for the length of rnd, nor for the order of steps 5 and 6, which only timing shows) |
| 9.5 | every failure; z = 0; all slots 0 | negatives, crafted, edge |
| 9.6 | length; decoding, order and check hash, each alone | response_negative, edge |
| 9.7 | z = 0; test of an output: right, wrong, other lengths, each error of Evaluate | edge |
