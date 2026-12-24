# Timings of the lattice-node prototype

These programs time the prototype in [the parent folder](../) for the tables of [the lattice-node design](../../../../notes/systems/lattice-node-design.md).

    bash times.sh build          # compiles every configuration into ../build
    PIN="taskset -c 2" bash times.sh run
    python3 tables.py > tables.out
    python3 totals.py > totals.out

Both `times.sh` commands also take a directory and the names of configurations. A whole run takes about 40 minutes on one core. Each configuration writes `NAME_times.out`, whose first two lines name the machine and the build options. A line of the form `label n 5 41.2 / 43.0 ms` gives the number of timings, the least and the median. In `scenario_*`, the label `r` is the joiner's receipt of one object from a co-payer. In `attest*`, the bytes on a timed line leave out the byte that names the proof's form.

| Configurations | Program | What is timed |
|-|-|-|
| `scenario_*` | `../node/end_to_end.cpp` | Every job of the full scenario, five times on one input |
| `chain_*` | `../node/wallet_chain.cpp` | A wallet and an aggregator on 16 distinct payments |
| `steps_*` | `step_times.cpp` | Hashing, naming, single steps, and the checks on a loose and a slim form |
| `year_*` | `sync_year.cpp` | One note over 103 epochs with residue evidence, in modes W and C |
| `trees_*` | `../node/gap_files.cpp` | Epoch trees and the steps of profile N |
| `device_*` | `../node/device_costs.cpp` | Build and scanning under each KEM |
| `joint_*` | `../node/joint.cpp` | Sessions of three and of seven co-payers |
| `attest*` | `../tests/attest.cpp` | The two attestations |
| `randomness` | `randomness.cpp` | A release with and without a stored pool of random bytes, and the rate of RDSEED. The pool enters by wrapping OpenSSL's `EVP_EncryptUpdate` at link time |
| `second_fold` | `../tests/second_fold.cpp` | A release and its check, with and without the second fold |
| `pad_leaks` | `../tests/pad_leaks.cpp` | Releases on and off an attacker's list, and how often a threshold, set on half of them, tells them apart in the other half |

The suffix names the build: `cap` is the default, `nocap` lacks the challenge cap, `zeropad` also leaves the column pads at zero, `nopad` also removes their checks from the circuit, `stock` is the standard signature variant, `nplus` is profile N+, and `noifma` is compiled without AVX-512 IFMA.

A time for a job is the sum of the medians of its steps, with the work of building their witnesses from chunks and signatures. It leaves out signing on the device and the encoding of a loose form, which `chain_*` and the year in `trees_*` include, since they read the wall clock. A year in mode W leaves out the tests of the evidence files and the Pair steps, which a wallet does once for all its notes. Both have rows of their own. A validator's time per payment leaves out parsing and the lookups in its window.

`tables.py` takes the median over the runs of a configuration and prints one table for each appendix of the page, followed by the sums that the comparison tables quote. `totals.py` computes the loads of a whole network from the default build's figures. Both read the files through `measured.py`.

The files in this folder come from an Intel Xeon 8375C (Ice Lake). [`epyc/`](epyc/) contains the same runs except the last three, on an AMD EPYC 9R14 (Zen 4), which is roughly 1.6 times as fast, with their tables from `python3 tables.py epyc > epyc/tables.out`.
