# The recursive design: bytes, reads and times

This code goes with [the recursive design in full](../../../notes/systems/recursive-design-specification.md). Each `NAME.out` is the output of the program of that name. Unless we say otherwise, the Python programs need only Python 3, and run as `python3 NAME.py`.

- `bytes.py` computes the figures on bytes in Appendices E, F and G: bodies and memos for each ML-KEM set, on-chain bytes per payment at several loads, the load at which they draw level with Tachyon's, and bytes per day and per year. It also gives the mean number of addresses that reveals all of an account's KEM keys, and the probability that the fixed-work sampler runs short. With the argument `svg` it prints the figure of Appendix F.
- `channel_costs.py` computes what copied tags and a long sleep cost the channel wallet, and how long its second payment waits (Appendix G). It imports [the model of daily reads](../../wallets/file-keeping-wallet/), so its totals are estimates on that model's traffic.
- `terms.py` evaluates the bound from terms to a random oracle (Appendix B), the spread of ML-KEM-1024 and the terms of Theorem MS (Appendix G), and the load of a node that checks every upload (Appendix F).
- `history_times.sh` times [the stand-alone history prover](../../sets/pruned-epoch-nonspend/) on one core, for the table of Appendix F. Run `build.sh` in that folder first. The saved output is from an Intel Xeon Platinum 8375C.
- `firmware.py` is for *The device's firmware* in Appendix G. It runs [the wallet shell](../../shared/device-shell/) around the hash signer on each kind of request, and reports cycles, bytes and RAM. It then sets the signers side by side, reading each one's mean from the saved output of its own folder, and turns cycles into seconds. It needs [the emulator's tools](../../shared/cortex-emulator/).
- [`limits/`](limits/) evaluates the limits of Appendix A, [`vectors/`](vectors/) has test vectors for keys and [cc words](../../../notes/systems/recursive-design-specification.md#the-cycle-and-either-order), and [`deletions/`](deletions/) tests that the rules are needed (§19).
- [`wallet-games/`](wallet-games/) plays the wallet games of Appendix B on the wallet program and on faulty variants of it.
- [`options/`](options/) has the counts and one timing behind Appendices H and I.

`bytes.py` counts bodies and memos from the wire format. It reads the sizes of our block proofs from the saved outputs of the programs that compute or make them, and takes Tachyon's from [`tachyon-sizes`](../../shared/tachyon-sizes/). The shares of first contacts and posts are inputs.
