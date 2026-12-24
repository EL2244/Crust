# A separate seal for links and signatures

This is the seal in Appendix B of [signing and proving in either order](../../../../notes/keys/either-order-signing.md), for both schemes. It is [the masked seal](../../../shared/masked-seal/), built with `-DWITH_LANE`. A slot holds the odd half alone, the list holds one item a group, and [the signature lane](../lane/) runs in the clear in place of step 1's draw. The lane's messages are not masked, so this seal does not hide.

| File | What it holds |
|-|-|
| `lane.cpp` | The lane on the seal's transcript |
| `files.py` | The circuit file. The seal checks its levels against the tests of [Lemma 3](../../../../notes/recursion/masked-wallet-aggregation.md) when it loads them |
| `test.c` | Altered seals, lists and files, false rows and false lane words |
| `run.sh` | Builds, samples 1,024 groups for each scheme, and writes `seal.out`. `run.sh time` prints the times |
