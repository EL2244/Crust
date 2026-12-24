# The list-rejection signer

This folder implements section C of [List rejection and a 2.9 kB rerandomizable signature](../../../../notes/keys/list-rejection-signature.md) for all six parameter sets: a reference in Python, and a device signer in C and assembly for [the Cortex-M4 emulator](../../../shared/cortex-emulator/). Each set has two builds, one with BLAKE3 and one with SHAKE256. `sh run.sh` writes the `.out` files, in about eight processor hours, most of them for `costs.out`. It needs a C compiler, what the emulator needs, and the Python packages numpy, scipy, mpmath and blake3.

| File | What it does | Output |
| --- | --- | --- |
| `tables.py` | Makes a build's constants: parameters, the tables of $P_1$ and $P_2$, the pick's bounds and the coder's frequencies | |
| `reference.py` | KeyGen, Rand, tags, Sign, the output signer and Verify, with exact integers and 400-bit decisions | |
| `scheme.h`, `signer.c`, `verifier.c` | The device code: steps 1 to 8 of Sign, and Verify | |
| `kernels.py`, `portable.h` | The inner loops, in Thumb-2 assembly and in C | |
| `host.c`, `device.py` | The device code on a host, with Rand and the output signer; building and requests | |
| `tests.py` | Compares the emulated device with the reference byte for byte, and alters requests and signatures | `tests.out` |
| `checks.py` | Makes a signature that fails one check of Verify alone, for the norm, the index $j$, the challenge and the range of $\tau$, and shows that it passes without the check | `checks.out` |
| `certify.py` | Evaluates Lemma 11 on these tables, the pick's constants and a bound on the precision $\eta_s$, and measures the device's arithmetic against the reference | `tables.out` |
| `rates.py` | Measures the rates of Rand, the key filter, the trials, the loops and the coder | `rates.out` |
| `costs.py` | Runs 5,000 signatures of each build in the emulator, and counts instructions, cycles and memory | `costs.out` |
| `exits.py` | Compares the cycles of each step of a trial with what happened in it | `exits.out` |
| `attacks.py` | Injects faults into the signer | `attacks.out` |

## The build

- **Hashes.** Every input is $pid$, a role of 8 bytes and the fields. The challenge hash has two stages: a 64-byte digest of $(w,\mu)$, and then one output for every three queries. A query reads bytes from its third of the output until they name $k$ distinct positions, and from a further output if they run out. With BLAKE3, the input of a long output ends in a block of zeros, so that the output depends on a 256-bit chaining value.
- **The nonce.** A magnitude in block 1 comes from a cumulative table with 32-bit weights, by a binary search of fixed length, and gets a sign bit. In block 2, eight grid steps get computed weights and the farther ones constant weights, which sum to $2^{32}$ for every $u$.
- **The pick** rounds $g$ to $2^{-10}$ bits, adds in 16 bits, and reads $u_a$ in units of $2^{-14}$ from a table. A sum that wraps gives a wrong $u_a$, and `tables.out` bounds the mass that this adds.
- **The tests** compare 192 random bits with a quotient of 224-bit numbers.
- **The signature** holds the low bits of $Z_1$, then zeros, then an rANS stream of $c$, the high parts of $Z_1$ and the hints, which starts from $j$. Once $j<N_L$, no other bytes decode to the same values, so the comparison with the encoding has no case of its own in `checks.out`.
- **Memory.** The matrix $A$ is in flash, transformed modulo two primes. The key's transform is recomputed for each list. The request is taken to lie in the device's RAM: it is read in place, more than once, and is not counted in `costs.out`. The signer does not wipe its memory, and leaves that to the firmware around it.

The display is a call that approves everything, the digest of the tables is the image digest that the firmware around the signer passes in, and there are no nullifiers, tree, balance or proofs. The relation is not implemented, nor are the host's rules. The time of a trial depends on the list's repeated positions, and on a far grid step, which has probability $2^{-27}$ for each coordinate. Tables are read at secret addresses, and nothing is masked. Seeds, requests and the random word come from fixed test seeds.
