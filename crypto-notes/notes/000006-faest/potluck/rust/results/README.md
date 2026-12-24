# Measurement records

Each folder `run-*` contains the output of one run of `scripts/reproduce.sh full`, one file per section of the script. The records here are compressed by `xz`; the tools read them in that form or plain, as the script writes them. `tools/report.py` merges the two runs into [results.md](../docs/results.md), and the quantities are defined in [measurements.md](../docs/measurements.md).

One command is recorded on every line of a `.jsonl` file. Its `case` field identifies the backend, group, parameter set, protocol, network, batch size and [round price](../docs/protocols/fewer-rounds.md), all of them settings that the costs depend on. The `build` field names the processor and the hash of the binary. Broken down by stage, the `costs` field gives the time, bytes and one-way rounds of every party. Table totals leave out `connect`, add up the remaining stages, and report the party whose sum is largest. The default case, where a presignature needs 13.0 MB and 200 rounds, can be found in `headline.jsonl.xz`.

`single-signer.md` has the tables from three processes. Each single-signer figure in results.md is a median taken over the six processes of the two runs. `single-signer-glibc.md` holds three more processes on the same machine, with the lines that select the wiping allocator removed from `crates/faest/examples/speed.rs`.

The other files record tests and checks.

| File | Content |
| --- | --- |
| `byte-check.md` | The last table of a run of `scripts/reproduce.sh quick` as root on an Intel Xeon. It compares the kernel's byte counts with the metered ones. |
| `differential.md`, `vectors.md` | The output of `scripts/differential.sh`, and of `scripts/vectors.sh` on the complete sets of published vectors, both on an Intel Xeon with AVX-512 |
| `fuzz.md`, `miri.txt` | The output of `fuzz/run.sh` and `fuzz/planted.sh`, and of `tools/miri.py` |
| `skip-checks.txt` | One line for each check or pad that `scripts/skip-checks.sh` removes: whether a sweep or only a targeted test notices, the name, and the first tests that fail |
| `taint.tsv` | One row for each line of source in [public.txt](../tools/taint/public.txt) and one column for each build that `scripts/taint.sh` was run on. A 1 marks a line that every run reported, and a ~ one that only some did. |
