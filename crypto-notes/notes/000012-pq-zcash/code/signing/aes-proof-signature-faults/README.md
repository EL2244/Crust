# The AES proof signature under faults and inside a recursive proof

Code for [the supplement on faults](../../../notes/signing/aes-proof-signature-faults.md). In `machine/` and `circuit/`, `bash run.sh` prints what is stored in `run.out`. `NAME.out` is the output of `python3 NAME.py`.

## `machine/`: schedule S as an executable model

`machine.py` runs the signing schedule of Section S3 with symbolic hashes and a tree in two parts. It tries a finite menu of faults in each cell and stored word, and checks an invariant that covers every order of honest cells. It then samples the states that a faulted run can leave behind, and faults the first three cells of the next run. Cells, stages, rules and the words *true* and *rerun bit* are those of Section S3, where M is the stage that computes the proof's messages, and Noise and Out are cells 6 and 17.

The output lists the violations found, so `{}` means none. A `secret` is a secret value that was sent. A `twin` is a reply on the true tape for false challenges, which would be a second opening. A `bit` is a fault on secrets that changed the reply or its time. The code calls an approval a *press*.

Schedule S has no violation. Each of nine variants drops one rule, and then has one:

| Variant | What changes | Violation |
| --- | --- | --- |
| `pad` | The padding of the opening is not checked | `secret`, `bit` |
| `tight` | The time bounds leave no slack for rerunning an exhausted M | `bit` |
| `noiseblank` | Without an approval, the cell Noise overwrites the noise | `twin`, when cells are reordered |
| `noisecut` | Noise can be cut off after writing two of its three copies | `twin` |
| `outblank` | Out ends at once on a blank input | `bit` |
| `outbit` | Out reads a rerun bit | `bit` |
| `w1early` | The second wipe starts as soon as the first ends | `bit` |
| `t0` | A later press of the button moves the time of the reply | `bit` |
| `short` | A run without an approval refuses early | `bit` |

## `cost/`: the cost of schedule S

`schedule.py` runs [the bare signers for S and S⁻](../aes-proof-signature-flat-design/device) on [the emulator](../../shared/cortex-emulator), reads off the time of each stage, and computes the table of costs in Section S3, the third lane, the extra RAM and the probability that a search gives up. It needs what those signers need.

## `circuit/`: the verifier as constraints

These programs write the verifier of Section S4, for suite C, as the constraints of a recursive step. The code calls a constraint a *row*.

- `generator.py` writes any number of signature checks with one shared appendix.
- `expander.cpp` expands a signature into the record that the circuit reads. Its functions begin with `ls_`, after the signature's short name in the reference code.
- `link.py` writes the part of the link that opens the commitment to a hidden key: ten hash calls and the products of the checksums.
- `aes_rows.py` writes AES itself as constraints.
- `steps.py` computes from these counts and [the layout of the design's circuits](../../shared/recursive-proof) how many checks with one appendix fit in each step, and the steps after approval.

`run.sh` lays out the constraints, counts them and checks the layout. It then evaluates them on honest signatures and on the test vectors. It uses [the reference signer](../../shared/aes-signer), whose README lists the requirements, and [the layout tools](../../shared/row-layout).

The sets `short` and `fast` are formats 1 and 2 of [Section S1](../../../notes/signing/aes-proof-signature-hiding.md#s1-byte-specification). The hidden-key sets are `p5s` and `p5f` (formats 3 and 4), and `p4s` and `p4f` (formats 7 and 8). In the counts by phase, a *twist* is a power of the Frobenius map.

The last test, headed `census`, changes each variable of the circuit and each byte of a signature in turn. A `PASS` line counts changes that the constraints accept. These are the padding after the last Merkle node, which the circuit does not read, and other good nonces for the appendix. The circuit also accepts wider nonces and more Merkle siblings than the ordinary verifier, which Lemma S4.1 allows for.
