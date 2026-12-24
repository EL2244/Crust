# Key proofs on BLAKE3

A *key proof* shows knowledge of $(\alpha,a)$ with $u=H_{202}(\alpha,H_{201}(a))$, and is bound to a message $f$. It is the signature of [one signer's proof per payment](../../../notes/signing/signer-proof-payments.md), and Section 1 of [the page on signers that answer with proofs](../../../notes/recursion/proof-cycle-twins-signers.md) describes how it is hashed. This crate has the signer, the verifier Ver, and the verifier Chk that circuits run on several proofs at once.

| File | What it holds |
|-|-|
| `program`, `format` | The relation as 340 rows on 64-bit words, read from [the compiler's output](../../keys/hash-key-blinding/row/prog/blind.json); shapes, and the word $\varphi$ that names a format |
| `signer`, `prove` | Keys, masks and the prover |
| `verify` | Ver |
| `joint` | The advice for Chk: the messages of the joint run, and roots. Anyone can compute it from the proofs |
| `text` | Chk as a list of operations on words, term for term the text in [`Blake3Verifier.lean`](../../../lean/shared/recursive-ledger/RowVerifier/Blake3Verifier.lean). [The prototype](../../signing/signer-proof-payments/prototype/) compiles it into circuits |

## Running it

You need AVX-512 and carry-less multiplication. The hash calls use [`../blake3-lanes`](../blake3-lanes/). `run.sh` runs the tests and writes `vectors.txt` and the `.out` files, and `run.sh lean` also runs Lean.

- `tests.out`. Honest proofs pass Ver and Chk, in two shapes. A change to any byte, to the statement or to the format is refused. A prover with a false witness, a changed message or masks that break a required relation fails exactly one of the verifier's tests, so the proof passes once that test is removed. Five forgeries in `forge` do the same for the tests of Chk.
- `counts.out`. Hash calls and products in Chk.
- `bench.out`. Median times on one core of a Xeon Platinum 8488C.
- `check.out`. [The Python verifier](../../keys/hash-key-blinding/row/verify_blake3.py) on the vectors.
- `lean.out`. The Lean models of Ver and of the signer, compiled and run on the vectors, by [`RunKeyProofs.lean`](../../../lean/signing/signer-proof-payments/tools/RunKeyProofs.lean). The signer's model gives the same cap, nonces and messages.

## Formats

Words have 32 bytes, and numbers are little-endian. A line of `vectors.txt` holds, in hex, the two halves of $a$, then $\alpha$, $f$, the two halves of $\mu$, $\omega$, $u$ and the proof. `keys.out` has the derivation for the first line.

- **Keys.** $\sigma$ is SHA-256 of three words: the number 307, the network's number and the master secret. With id the 80 bytes chain, kind (8 bytes), algorithm (8 bytes) and label, $a$ is 64 bytes of KMAC256 under $\sigma$, with customization `pq eo`, on the 8-byte number 0 and id. $\mu$ is the same on the number 1, id, $\varphi$, $d$, $o$, $u$, $\alpha$, $\omega$ and $f$.
- **Calls.** A call is one keyed compression of 64 bytes, with the counter `0xe0b1` · 2^48 + kind · 2^40 + number · 2^32 + index. The kinds are 1 step, 2 column, 3 node, 4 squeeze, 5 mask, 7 format and 9 joint step.
- **Masks.** Mask call $i$ has the first half of $\mu$ as key, and the second half and $\omega$ as block.
- **Proof.** The cap (32 bytes); 36 messages, each followed by a 4-byte nonce, the least that works; 28 openings, each six symbols and six siblings from the bottom up. That is 11,536 bytes.

## Where it stops

The code is not constant-time, and does nothing against faults.
