# Code for the hash-based ring signature

These programs go with [the hash-based ring signature and one-message transaction](../../../notes/keys/hash-ring-signature.md). Two scripts compute its bounds and sizes, and a Rust prototype signs, spends and verifies. A second prototype tries out the nullifier sketched in Section H.

## Bounds and sizes

Run a script as `python3 NAME.py`. Its output is stored in `NAME.out`.

- `parameters.py` computes the error terms of Lemma 3 and Theorem 5, the length of the grinds, and the number of quantum queries at which the bound reaches 1, for the small and fast sets of P1 (`s` and `f`) and for P2. It samples the density of short openings, and the share of challenges that can be answered once a copy has been opened twice.
- `sizes.py` tallies the byte size of each form, of sketches and of hints. It counts the honest queries behind a transaction, evaluates the bound of Proposition 6, finds where the classical bound and the quantum term of the signed variant reach 1, and projects growth under a load of 100 transactions per second. The timings it uses come from `prototype/times.out`, and Tachyon's sizes from [`shared/tachyon-sizes`](../../shared/tachyon-sizes).

## The prototype

`prototype/` implements the ring, direct and split forms with BLAKE3, at P1 and with 128-bit seeds. It needs x86-64 with carry-less multiplication.

```
RUSTFLAGS="-C target-cpu=native" cargo run --release -- MODE
```

| Mode | What it does | Stored output |
|-|-|-|
| `test` | Runs honest, altered and false proofs, removes single checks to show what they stop, and measures cheating rates at a toy size | `test.out` |
| `ledger` | Tests old anchors, sketches, retries and forced passes, and runs a rank test of the verifier's view | `ledger.out` |
| `context` | Uses one seed in two contexts, without and with the context in the oracle's input | `context.out` |
| `reopen 100` | In each of 100 trials, opens one copy twice and tries to forge under its tag, for at most $2^{28}$ queries | `reopen.out` |
| `s D 22 2 32 3 20 256` | Measures one size. The arguments are the set (`s` or `f`), the form (`R`, `D` or `S`), the shape $m_b,d_b,m_t,d_t$, then $\log_2$ of the rows and the bits in a seed | `sizes.out` |
| `time 41 s D 22 2 32 3 20 256` | Times each step at one size, over the given number of runs | `times.out` |
| `wallet` | Times the wallet's side of the split form, in the shape for $2^{26}$ rows but without a table | `times.out` |
| `pass-p2` | Times a pass over $2^{24}$ rows with the fields of P2, beside one with those of P1 | `times.out` |

The runs that produced `times.out` are listed in `times.sh`. Times in that file are given in milliseconds, and `src/times.rs` explains each field. We performed these runs, and the runs behind `reopen.out`, on one core of a Xeon Platinum 8488C. Seeds and salts change from run to run, and the toy rates, the forgeries and the proving times change with them.

In `src/`, `base.rs` has the field, the oracles and the seed trees, `relation.rs` the table and the relation, `tx.rs` the notes, prover and verifier, `main.rs` the tests and `times.rs` the timings. The tests set a few global switches, such as `MUT`, which removes one check. They are off by default.

The prototype is built for measurement. Its tables are mostly synthetic rows, at 80 bytes each in memory, its selectors have at most 128 bits, and it is not constant time. It keeps no record of opened copies, which a wallet must do, and it tests nullifiers after the pass rather than before.

## Nullifiers that hold the row's position

`positional/` puts the spent row's masked position into the nullifier, so that a note paid twice loses neither payment and a dummy cannot destroy a paid note. Our proofs do not cover it. It also departs from the main construction in other ways. A wallet's notes share trees, the salt is derived from the inputs, the number of rows is capped, and there are no credit tags. Its tree nodes, nonces and salts have 128 bits, below P1, and its test seeds and sketch keys are fixed.

Its modes are `test`, `rank` and `attacks`, each with a stored output. The last runs attacks on this design of ours, each with one safeguard off and then on. To measure a size, give the set, the flags, the shape and $\log_2$ of the rows. The flags are `S` for the split form, `R` for a ring, `2` for two trees in the direct form, and `C` for a full 256-bit challenge $\chi$ per output in place of a 128-bit one.
