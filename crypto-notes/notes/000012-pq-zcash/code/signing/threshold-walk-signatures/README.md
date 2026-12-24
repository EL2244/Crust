# Threshold walk signatures: code

Code for [One hash-based signature from a quorum of devices](../../../notes/signing/threshold-walk-signatures.md).

**The prototype** is the module `threshold` of the crate [`shared/blake3-proof/walk`](../../shared/blake3-proof/walk), whose tests run it at toy sizes (`cargo test -p walk --test threshold` in that workspace). The crate `prototype` here runs it at full size, on keys from fixed test seeds.

- `bash prototype.sh costs` prints `costs.out`: compressions and bytes for setup and signing, for 2-of-3 and for 3-of-5 in both layouts, and the rate at which a corrupt device forges at a toy size beside the bound of Corollary 3. It takes about a minute.
- `bash prototype.sh prove` prints `prove.out`: one joint, two separate and three separate signatures in two shapes of the BLAKE3 wallet proof. A circuit's count includes the hash of the statement and the call that gives the proof zero knowledge. The times are for one core of a Xeon Platinum 8488C, and the proof lengths vary by a kilobyte between runs.

**The scripts** run under `python3` with no arguments, and each has its saved output beside it.

- `cover_term.py` evaluates the cover term of Section B in floating point, and prints the cover terms, node counts and least path lengths of Sections F and G.
- `estimates.py` derives the remaining figures from the cover term, `costs.out` and `prove.out`: where Theorem 4's bound reaches 1/2 for one key, many keys and several lives, the work at setup, cycles, transfer times and the cost of steering.
- `cover_exact.py` asks how tight the cover term is, and needs numpy. It samples the opened paths of a 2-of-3 key at (L, h, w, g) = (96, 2, 6, 12). A dynamic program then finds the exact probability that a fresh path is covered in every layer of one class, summed over the three classes. The last two lines average over 150 sampled keys, so they carry sampling error, and give 140.5 bits at 2,048 paths and 119.6 bits at 4,096, where the bound gives 139 and 117. The earlier lines give the contribution of one of the 16 instances, for the number of paths at the start of the line.
