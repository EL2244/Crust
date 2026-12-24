# Code for the proof warden

These programs go with [the interactive warden](../../../notes/zero-knowledge/proof-warden.md). Run each script from this folder with `python3 NAME.py`. Its output is stored in `NAME.out`.

## The protocols at full size

`warden.c` runs the seven messages of Section D and the eight of Section F at profile P1, with both parties in one process. The statement is a preimage of a chain of BLAKE3 hashes. It needs gcc, AVX-512 and VPCLMULQDQ, and it is not constant-time.

    sh warden.sh test > warden_test.out
    sh warden.sh times > warden_times.out

The tests run honest sessions, with and without the device's cache, and then flip bits of the release, of the maker's messages, of the openings and of the statement. They also send a $q$ that passes every check but the one against the table, call the device again with another nonce or commitment, and let a warden that checks nothing release false proofs to the verifier. Seeds and messages are fresh in each run. The timed runs count bytes and operations for each party, and draw the warden's randomness from RDSEED before the clock starts. They take about a minute and 2 GB.

- `field.h` has the fields, the transposition of bits and the additive FFT. `hash.h` has BLAKE3's compression and BLAKE2b's. `iop.h` has the circuit and the proof system of Section B.
- A tag of the oracle is a BLAKE3 chaining value that names the statement, and the counter holds the position, as in Section G. The tags key, coin and com use BLAKE2b-512.
- There is no grinding and no approval by a user, and the device has one version with one circuit. A shift is sent as its free coordinates, so it always lies in Coin.

`m4_cycles.py` runs the device's operations (`m4_kernels.c`, `m4_clmul.s`, and BLAKE3 from [the AES signer](../../shared/aes-signer/device/)) on [the Cortex-M4 emulator](../../shared/cortex-emulator/), checks their results, and multiplies their cycles by the counts in `warden_times.out`. It leaves out the code around them.

## Toys

The toys work over GF(256), with truncated SHA-256 as the oracle. The field is small enough that a cheat passes now and then, and an honest session sometimes stops on a challenge that is not good.

- `iop.py` is the interactive oracle proof of Section B. It counts how often honest and cheating provers pass, and shows why the three claims of step 3 are combined with the powers η, η², η³ and never with the constant 1. Over GF(4), it checks exhaustively, for sampled good challenges, that the pads map one-to-one onto the messages.
- `warden_toy.py` runs the seven messages of Section D against makers that try to mark the release, with and without each defense.
- `seed_only_toy.py` runs the eight messages of Section F, without the user's approval. It tries rollbacks with each check removed, three ways for the host to resume a session (`pinned` is the page's resume rule), and a one-bit fault.

In `warden_toy.out`, the first word of a line is the maker's strategy and the second is the defense removed, if any.

| Strategy | The maker | Defense removed |
| --- | --- | --- |
| `honest`, `false` | follows the protocol, with a true or a false witness | |
| `coins` | derives its randomness from a key shared with the observer | `nog`: no shift; `gfirst`: the shift is sent before the commitment |
| `plant` | plants keyed digests in a quarter of the blocks | `nocap`: no salted caps |
| `sib` | alters one leaf in every block | `pathonly`: only the opened positions are checked |
| `nonce` | wants a nonce whose keyed bit is 0 | `mnonce`: the maker chooses the nonce |
| `lie`, `lieq`, `abort` | changes a short message, changes q or stops, whenever a keyed bit is 1 | |
| `short` | is honest, and the release loses some of its openings | |

## Counts and bounds

- `costs.py` gives the parameters, hash counts, sizes and true randomness for seven messages (Section G), a size model for a tail in the style of WHIR, and the gate counts of three compression functions.
- `seed_only_costs.py` gives the costs and forgery bounds for eight messages (Section F), the bits of the seed that refusals can spell, the bounds for a signature inside the host's proof, and the leak from aborting 1% of sessions.
