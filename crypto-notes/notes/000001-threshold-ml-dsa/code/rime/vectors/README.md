# Rime: test vectors

These files are for checking an implementation against the [Python reference](../reference), which generates them with its script vectors.py:

- transcripts.jsonl: complete protocol runs;
- clear.jsonl: runs of the clear form;
- shaped.jsonl: runs with shaped nonces;
- functions.jsonl: individual functions.

In its tests, the Rust crate checks the vectors for those forms that it builds.

A file has one JSON object on each line, and the keys are all test values. A *digest* means the first 16 bytes of SHA3-256, written in hex.

## Protocol runs (transcripts.jsonl)

A line records the suite byte, t, n, a seed, the signers, ctx and msg. The parties generate a key under the group name "test", and the signers go on to run sessions s = 0, 1, ..., stopping at the first session that produces a signature. The field steps records the messages, each by its label, length and digest. The fields pk and sig are also digests.

Some lines carry fields beyond these, for protocol options:

- host: two signers use the schedule that saves a round, and the coordinator runs next to that signer.
- local: when the option of wanted attempts is on, this signer gets its Sign request before the others.
- k: an input to the option of fewer attempts.
- repair, with helpers: after the key is confirmed, the party that repair names signs with a share that the parties listed in helpers restored.

A string of fresh bytes is SHAKE256 of the seed followed by an ASCII label:

| Label | Bytes | Use |
|-|-|-|
| identity/i | 32 | the seed of party i |
| run/i | 32 | its run of key generation |
| ack/i | 32 | its acknowledgement |
| handle/i/m | 48 | its handle number m, counted from 0 at Offer |
| name/i | 32 | the name of the request for its first handle (suites 9, 14 and 16) |
| salt/i/s | 32 | the coordinator's salt for party i in session s |
| pick/s | 32 | the string that selects the audits (suites 9, 14 and 16) |
| search/s | 32 | the start of the coordinator's search (suite 13) |
| repair/p | 32 | the seed of the new device of party p |

Step labels are keygen/k/party/i, keygen/k/reply/i, keygen/certify/i, recovery-data, offer/i, s/STEP/request/i and s/STEP/value/i, with STEP any one of commit, reveal, bind, sign and respond. There are three exceptions:

- Suites 9, 14 and 16 have offer/request/i and offer/value/i where the others have offer/i, and each value comes after its 64-byte frame.
- For the remote signer in the two-signer ordering, the step both stands in for reveal and sign.
- A repair adds ack/i, confirmed-record, repair/key, repair/parcel/j and repair/box.

## Clear form (clear.jsonl)

clear.jsonl holds runs of the clear form, laid out like the protocol runs. The field mode holds the mode that all sessions use, and the second call of Respond is logged as the step again. The field attest lists cells. For entry number s of the list, counted from 0, session s ends after Reveal, and the two signers of lowest index attest the cell in that entry against each other in the step attest, using the 32 bytes attest/i/s.

## Shaped nonces (shaped.jsonl)

shaped.jsonl starts with runs with shaped nonces, in the layout of the protocol runs, and continues with lines for single calls. In those lines, share is the vector L u before Scale, with the first peak coefficients of its second part at the largest value. The fields check, kappa, a, d, y, ahead and e hold what KeyCheck, HalfLogDet, Short, Digits, Shape and line 1 of Accept return on key, label and ctilde.

## Individual functions (functions.jsonl)

The function appears by name in fn, and its result in out. Values are encoded like this:

- Vectors go into digests as 32-bit little-endian integers in two's complement. Where a draw fails, out is the string "fail" in place of a digest.
- An input [HEX, M, LESS] denotes the vector with entry p equal to the unsigned 32-bit little-endian integer at byte 4p of SHAKE256(HEX), reduced mod M, minus LESS.
- key-check and accept use the share (s1, 4 s2), and where the fields nom, tilt and off are present, they override those of the row.
- If a filter line has a field c, c lists the positions of 1 and of -1.
- In sample-tied, once the 36 high bits of lanes i, i + 1, ... of string i (as many lanes as the field ties says, numbered mod the number of lanes) have been set to those of their thresholds, the sampler reads SHAKE256(blocks) in place of F.
- A row line digests the integers of the row as decimal text with single spaces between them: T, N, vp1, vp2 (0 and 0 for stock pieces), K, the other columns as the specification prints them without scaling, and L.

Where an integer can exceed 53 bits, it is written as a string.
