# Ticket KEM: prototype, circuit and timings

This code goes with [the ticket KEM](../../../notes/delivery/ticket-kem.md), in which many senders share one lattice ciphertext. Each Python or C program has its command on its first line, and each `.out` file is the output of the program of the same name.

| Program | What it does |
|-|-|
| [`prototype.py`](prototype.py) | Addresses, packing, the quantizer, the sender, a validator that recomputes the packing, and decryption, at all three parameter sets and both tag lengths. It tests honest, malformed, re-tagged and altered outputs, and two variants of the scheme that each drop a rule |
| [`mismatch.py`](mismatch.py) | Recovers $s_0$ from a wallet of the prototype that decrypts without checking validity |
| [`circuit/`](circuit) | The sender's relation, proved together with a payment |
| [`sizes.py`](sizes.py) | The failure bounds, lattice block sizes, byte counts, products and hash calls of Sections A and G. It uses [`lattice_size.py`](../../shared/lattice_size.py), [`lattice_prices.out`](../../shared/lattice_prices.out), [Tachyon's sizes](../../shared/tachyon-sizes) and `circuit/sizes.out` |
| [`points.c`](points.c) | Counts the test points exactly, with a segmented sieve |
| [`times.sh`](times.sh) | Builds and times the four C programs below |

The prototype checks relations on their witnesses. It gives each address a seed of its own, and has no underlying transaction, signature, retries, expiry, set name or pointer. In `prototype.out`, "the first key and the tickets open the payment" starts from a known $s_0$.

## Timings

These programs are tuned for speed and do not run in constant time. All hashing goes through SHAKE256, on inputs of the correct lengths, and the SHAKE256 implementation has been checked on a single test vector. A digit in parentheses at the end of a line of times is a checksum that keeps the work from being optimized away. Common code lives in `keccak.h`, `challenge.h` and `fft.h`.

- `ticket.c` derives one ticket again, using double precision and a 128-bit remainder. It checks $u$ and $\tau$ against schoolbook products on 200 inputs. The ticket's fingerprint is only timed. The three sets have ranks 22, 23 and 23.
- `scan.c` computes the pads of a record, decodes them and evaluates the headers, on random keys and data. It checks pads and values against integer arithmetic, and the decoder on noise within the bounds of Lemma 3.
- `hashes.c` does the hashing, sampling, dither and challenge of a scan. It counts the note commitment as one call.
- `validate.c` does a validator's work on a record with recomputed packing, and the aggregator's proof of work, timed on $2^{22}$ nonces and scaled to $2^{24}$. Its ring products use double precision, and are checked against schoolbook products on one group of each level. Consensus code would need arithmetic that is exact on every input.
