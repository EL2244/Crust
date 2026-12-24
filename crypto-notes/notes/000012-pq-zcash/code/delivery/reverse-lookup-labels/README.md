# Reverse lookup and labels: sizes, times and toy models

These programs go with [the page on reverse lookup and labels](../../../notes/delivery/reverse-lookup-labels.md), and use its names. Run each script with `python3 NAME.py`; its saved output is beside it, with the ending `.out`. The label scripts need numpy.

| Program | What it does |
|-|-|
| `lock_size.py` | Sizes a conjunction obfuscator by the formulas of [Cousins et al.](https://eprint.iacr.org/2017/844), as a proxy for a lock |
| `schedule.py` | Computes the waits, rounds and scans of the schedule in Proposition 1, and the age at which lookup breaks even |
| `clear.c` | Times the clearing of one note for one epoch with BLAKE3, in a batch and with a gap |
| `sizes.py` | Chooses parameters for the two label schemes of Section 4, tests them in exact integers, and computes the table of Section 6 |
| `lookup.py` | Searches a ledger of 16 epochs for double spends, with all the rules of Section 3 and with each of several removed. It also tries false openings of a lock, crowded tables and links between versions |
| `label_model.py` | The algebra of Section 4 at toy sizes |
| `label_tests.py` | Tests release under worst-case noise, and runs attacks on the two label schemes, without and with the rule that stops each |

The lookup model treats encryption and locks as ideal, and leaves out the nonce in a fact's leaves. The label model uses LWE far too small for any security, and its ratchet derives the shift $r$ from the node alone, where Section 4.4 chains the shifts.

`sizes.py` and `lock_size.py` follow [Bossuat et al.](https://eprint.iacr.org/2024/463) for their caps on $\log_2 q$. `schedule.py` charges 112 s for a scan, the time of one batch in the DEPIR of [Xiao et al.](https://eprint.iacr.org/2026/243), and reads the times in `clear-times.out`.

`clear.c` needs an x86-64 processor, 8 GB of memory and the BLAKE3 C sources, in the folder `$BLAKE3`. The command to build it is at its top. `clear-times.out` holds one of three runs on one core of an Intel Xeon Platinum 8375C at 2.9 GHz, which agreed to within 6%.
