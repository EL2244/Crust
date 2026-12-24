# Code for the lock-first ledger

This folder holds the circuits and computes the figures of [the page on gap covers and a lock-first ledger](../../../notes/systems/lock-first-ledger.md), and tests a toy version of its rules. Run each script from this folder with `python3 NAME.py`. Its output is stored as `NAME.out`. Only `kernel.py` needs numpy.

## The circuits

[`wallet/`](wallet) is a Rust crate with the host and device relations (R1–R6, Section D of the page) as circuits for [the shared BLAKE3 prover](../../shared/blake3-proof). It needs AVX-512 and carry-less multiplication.

    cd wallet
    export RUSTFLAGS="-C target-cpu=native"
    cargo test --release --test rules | grep '^test .*[.] ' | grep -v result | sort   # tests.out
    cargo run --release --bin sizes               # sizes.out
    RAYON_NUM_THREADS=1 cargo run --release --bin sizes times   # three times: sizes_times.out
    python3 certify.py                            # certify.out

- `src/host.rs` and `src/device.rs` are the relations, for two slots, two outputs, 14 lookups per slot and a ternary commitment tree of depth 24. The digest $d$ covers the fields that the relation reads and the digest $sd$, which binds the other effects. The public words are a hash that the verifier computes, of $d$ and $aux$ for the host and of $aux$ for the device. Both circuits also accept a preimage of zero, the trapdoor.
- `tests/rules.rs` checks honest spends, checkpoints, denials and jumps. It then runs attacks, each of which must fail at one named check and pass when that check is deleted. A last test makes proofs, which must fail for a false witness or altered public words.
- `sizes` proves and verifies 21 payments that use every lookup. Times are medians, and proving includes making the witness and checking the result. The host and device proofs each have a set of parameters, their *shape*. Both shapes commit with binary Merkle trees, so the proofs' lengths are fixed.
- `certify.py` evaluates the round errors of the two shapes with the functions of [`shapes.py`](../../short-proofs/blake3-leaf-proof/shapes.py).

BLAKE3 serves as both $G$ and $h$, under disjoint tweaks. Keys, salts and the provers' seeds are fixed test values, and the code is not constant-time.

## The figures

Locks are in blocks of caps, so that the caps of one block's transactions count as 1. A kB is 1,000 bytes.

- `draw.py` reads `wallet/sizes.out` and gives the size of a draw to the next two scripts. It prints nothing.
- `schedule.py` simulates ten years of audits that merge like the carries of a binary counter, and compares the resulting lock with the bounds of Theorem 2 and with late challenges. It also counts bytes, and gives the lock at P2. The simulation ends before the last audit has been fully published, so the bytes that it reports as used can fall below the budget.
- `bounds.py` evaluates the three bounds of Theorem A, the cost of the reductions, the example for Lemma 1, the cost of thinning and the other costs of Section H. It takes the gate count of BLAKE2b from [the tower theorem's output](../../quantum-proofs/tower-quantum-theorem/bounds.out). It also spot-checks the inequalities of Lemma 13 and Proposition 2.
- `kernel.py` runs a local search for inputs to Lemma 13 that need a constant above $2\ln 2$, and finds none. It also checks that the chord in the proof of the general case is the best of its kind.

## The toy ledger

`fuzz.py` runs random attackers against a toy ledger, in deadline mode and in audit mode, and checks that it stays solvent and that honest notes can still be spent. The toy has ideal proofs, and audits at 16 bits. It omits fees, checkpoints made by witnessed transactions, bounties, gap leaves, jumps and dead transactions ([Section D](../../../notes/systems/lock-first-ledger.md#d-the-ledger)) and thinning ([Section A](../../../notes/systems/lock-first-ledger.md#a-gap-covers)). Junk carries a wrong tag by definition, so the toy says nothing about forging tags.

With all rules on, shown as `-`, the search finds no failure. The script then breaks one rule at a time:

| Switch | What it breaks |
| --- | --- |
| `no_cap` | An unverified output can be spent above its cap |
| `no_ck_cap` | The same, for checkpoints only |
| `no_c_le_s0` | An unverified checkpoint can start after its own birth |
| `pub_uncapped` | A transaction's cap leaves out its outflow from the pool |
| `void_refund` | A seized cap goes back to the bond's owner |
| `queue_now` | A conflicting transaction takes effect without queuing |
| `tag_unchecked` | The relation does not check the tag |
| `uniform` | Draws ignore the caps |
| `fixed_s` | The number of draws stops growing with the total cap |
| `excl_after_draws` | Items can be excluded after the challenge is known |
| `excl_free` | Excluded items lose their lock |
| `no_new_lock` | A takeover locks nothing |

The random search catches every switch but three in audit mode: `no_c_le_s0`, `tag_unchecked` and `excl_after_draws`. `directed.py` plays out an attack on each of these, and on `fixed_s`, with the rule intact and with it broken. It also submits five malformed transactions, namely a negative output, a negative cap, a witnessed checkpoint, an output that names its own birth and an input that is not a leaf. A deficit results from each only when the test against it is off.
