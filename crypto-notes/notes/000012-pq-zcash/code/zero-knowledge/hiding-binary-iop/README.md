# Code for the hiding binary-field proof

These programs give the figures of [the binary-field proof that hides with any hash](../../../notes/zero-knowledge/hiding-binary-iop.md). The prover is the crate `prover` in [the shared BLAKE3 workspace](../../shared/blake3-proof), and the variant for other hashes is [`hashes`](../../short-proofs/blake3-leaf-proof/hashes).

| Program | What it does | Output |
|-|-|-|
| [`parameters.py`](parameters.py) | Counts the verifier's hash calls, the bytes of a proof and the prover's random bytes, for shapes with 256-bit digests and three-child Merkle nodes. It evaluates Theorems 1, 2, 4 and 7, the recurrence of Lemma 7, and variants (a), (d) and (e) | `parameters.out` |
| [`timings.py`](timings.py) | Times wallet proofs (`wallet`), merge proofs (`merge`) and merge proofs on several cores (`parallel 8`) | `wallet.out`, `merge.out`, `parallel.out` |
| [`rates/`](rates) | Times a hash call outside the circuit, the seeded generator and the processor's RDSEED source. `timings.py wallet` runs it first | in `wallet.out` |
| [`hashes.py`](hashes.py) | Times the variant on seven hashes, in nine pairs of hash and security level, and computes the round errors of its shapes | `hashes.out` |

The timed programs need AVX-512, carry-less multiplication and RDSEED. With `RUSTFLAGS="-C target-cpu=native"`, run `cargo build --release` in the shared workspace and in `rates`, and run `python3 hashes.py build`. Then `python3 timings.py wallet`, `python3 timings.py merge`, `python3 timings.py parallel 8` and `python3 hashes.py` print the four timed outputs, whose first lines name the processor. `python3 parameters.py` needs no build. [`quiet.py`](quiet.py) runs each program on an idle core, with an allocator that keeps freed memory. The code writes a level as $(k,d,t,g)$, where the page and `parameters.py` write $(k,d,g,t)$. In the 148-bit tree the wallet and merge proofs have 148 bits, and the two wraps 130. Sizes vary by a kilobyte or two between runs, and times by the luck of grinding.
