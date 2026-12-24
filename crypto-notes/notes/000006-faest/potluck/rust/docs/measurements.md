# Measurement method

Both `scripts/reproduce.sh quick` and `scripts/reproduce.sh full` build `tfaest`, run the benchmarks and print the tables. `tools/bench.py` can run other cases, and `tools/tables.py` summarises saved runs. `tools/report.py` writes [results.md](results.md), the paper's measured tables and its `numbers.tex` from the runs in `results/`, or from the output directories of `scripts/reproduce.sh full` that it is given as arguments. A separate driver, documented in [service.md](service.md#measurements), measures the example service.

## Setup

A benchmark case issues the commands that an operator would: `keygen`, `presign`, `sign` and `verify`. Each party runs as a distinct process with its own directory. It is pinned to one core and reaches the other parties over encrypted TCP. The setup uses no dealer, and the pairwise channel keys are all that the driver supplies.

Rows that do not say otherwise use the `tfaest` defaults: EM-128f, full malicious security, one pool covering the whole group, and the [round price](protocols/fewer-rounds.md) `low`. Under these defaults, all n parties are online for presignature generation and any t of them sign. The [rule against reuse](protocols/threshold.md#single-use) for signing is `external`. Under it, single use is ensured by a log that the deployment provides, and the benchmarks do not measure the cost of that log. The semi-honest rows are measured with a second binary built with the feature `comparisons`.

Every presignature is used to sign a freshly drawn random message, and the single-signer verifier checks each signature. `tools/verify.py` checks the first signature of each case once more, using the second implementation, `tools/faest.py`, which shares the [CRT tables](faest-prime.md#interpretation-of-the-v30-specification) with the Rust code. A failed step in any case stops the run, and none of that case's data is saved.

## Measured quantities

A presigning *session* produces one batch of presignatures. It begins when every party is connected and ends when the presignatures are in the signers' stores. Because no state carries over between sessions, each session includes the setup of the backend, all correlated randomness and all checks. The tools report the channel handshake as a separate item.

| Quantity | Meaning |
| --- | --- |
| wall | Elapsed wall-clock time |
| CPU | User plus system time over all of the party's threads, encryption and the kernel's TCP processing included |
| sent | Bytes sent to all peers, counting the channels' headers and tags but not TCP/IP headers; 1 MB is 10^6 bytes |
| rounds | The longest chain of one-way messages where each message was sent after the one before it had been read |
| memory | The process's peak resident set |

For each quantity we use the party at which it is highest. The tables give the median over sessions, with the minimum and maximum for wall times. Memory is the maximum over sessions. In the breakdown by stage, values are instead averaged over the parties, and the wall times there include waiting for slower peers. The breakdown books the recording of gates for a later check under evaluation, so the "check" rows understate the cost of malicious security. The full cost is the difference from a semi-honest run.

We launch the processes several times. In each launch the first session is *cold*, because it also faults in memory and builds tables. The later sessions, which resemble a long-running process such as the example service, supply the main figures.

In these cases signers communicate directly during signing, which makes the two signing rounds two one-way messages. Online time is measured from the point at which the signers are connected and have loaded their state. It covers the durable write that marks the presignature as used, the search for the counter and the verification of the signature. The "whole command" column of the tools' tables also takes in starting the processes, connecting, and reading the store and the public part of the presignature (150 kB for EM-128f).

## Validation

The parties' own meters count bytes and rounds. The metered CPU time, summed over sessions, is compared with the time the kernel charged to the processes. In the recorded runs the kernel's figure is 2 to 6% higher, because of process start and exit, and because the backend's memory is wiped after a session. `tools/tables.py results/run-*/*.jsonl.xz` prints this ratio for each case. The driver also logs, per launch, the number of cores kept busy by other processes and the time taken by the hypervisor, at a resolution of 10 ms per core.

Run as root under Python 3.12 or newer, the driver puts the parties on a private loopback interface and prints the ratio of the kernel's byte count, which includes TCP/IP headers, to the metered count. The runs behind results.md did not make this check. A run of `scripts/reproduce.sh quick` on another machine shows ratios from 1.002 to 1.011 ([byte-check.md](../results/byte-check.md)).

## Limits

* The parties all run on one machine and share its caches and memory bandwidth. The recorded results were obtained on a virtual machine with 32 single-threaded cores.
* Like `tfaest`, the single signer uses the wiping allocator, which keeps freed memory for reuse. With its default settings the glibc allocator returns memory to the kernel between signatures, which on this processor makes signing and verifying 33 to 46% slower on the "s" sets and up to 20% slower on the "f" sets ([single-signer-glibc.md](../results/single-signer-glibc.md)).
* A real WAN would be slower, especially on a new connection, because the networks are [emulated](protocols/channels.md#emulation) without loss or congestion control.
* The channel handshake is not emulated, and no LAN or WAN time is reported for it. Each new connection, including those for online signing, would add two and a half round trips and 2.4 kB.
* On this machine, durable writes take about 2 ms of the online time for 2-of-3 and approximately 3.6 ms for 11-of-21 (the column "disk wall" of `tools/tables.py`). These times depend on the disk.
