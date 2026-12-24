# Measurement records

One run of `scripts/reproduce.sh` measured threshold MQOM and Potluck, the threshold FAEST code of [note 000006](../../../000006-faest/README.md), on a virtual machine with 32 cores of one thread each (AMD EPYC 9R14, Zen 4; `machine.txt`). The method and the quantities are [those of note 000006](../../../000006-faest/potluck/rust/docs/measurements.md), except that its second check of signatures by a Python verifier for FAEST is turned off for MQOM. A round counts as one message delay. Of the [three rules](../README.md#single-use) for single use, signing is timed, as in that note, under the log rule, called `external` in the code, without the cost of the log itself; the rules with a fixed quorum and with overlapping quorums send no additional message. The times include the write to disk by which a signer binds a presignature to its message. The backend `rep3` is the three-party MPC and `shamir` the one for larger groups. The label `two-round+sketch` marks Potluck with its [compact table](../../README.md#tables), which holds the seed tree as sums of nodes.

A case is a combination of a parameter set, a number of parties, a trade-off between rounds and traffic, and a network. The records give the trade-off as the round price: `0` is the setting with the least traffic, `low` the default and `high` the setting with fewer rounds. A case is rerun if, during presigning, other processes kept more than half a core busy or the hypervisor took more than 0.05 of a core. Of the 42 cases, one was repeated; every retained case falls within these limits.

| File | Contents | Written by |
| --- | --- | --- |
| `mqom.jsonl.xz`, `potluck.jsonl.xz` | The records, one command to a line | `scripts/reproduce.sh` |
| `mqom.md`, `potluck.md` | Medians and ranges, and the costs of each stage of presigning and signing | `scripts/reproduce.sh` |
| `stages.out` | Measured traffic and rounds for expanding the seed trees in the MPC, against the counts in `code/costs.out` | `scripts/reproduce.sh` |
| `repeats.out`, `machine.txt` | The attempts at each case; the processor and the compiler | `scripts/reproduce.sh` |
| `reference.out` | The verdicts of the MQOM team's verifier on threshold signatures | `scripts/reference.sh` |
| `differential.md` | The cases in which the single signer and the MQOM team's code agree, from an Intel Xeon with AVX-512 | `scripts/differential.sh` |
| `fuzz.md` | Runs of the fuzz targets, and the planted faults | `fuzz/run.sh`, `planted.sh` of note 000006 |
| `miri.txt` | The tests under Miri, and the unsafe blocks of note 000006 that they reach | `tools/miri.py` of note 000006 |
