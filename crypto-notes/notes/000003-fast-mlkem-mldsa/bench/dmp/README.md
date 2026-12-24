# Apple's data-dependent prefetcher and ML-KEM

This probe tests whether the prefetcher described in [GoFetch](https://gofetch.fail) acts on the message that decryption recovers during ML-KEM-768 decapsulation in [our library](../../code/README.md), for keys in their standard encoding and for precomputed keys, in which the matrix is already expanded. It does on M2. On M4, DIT stops it. The sender chooses the message and can make eight of its bytes form an address. If the ciphertext is modified, whether these bytes arrive intact depends on the private key, and GoFetch's attack on Kyber builds on that dependence.

`./run.sh` builds the probe and runs it under macOS on Apple silicon. In class 1 the message contains the address of a chosen cache line, the marked line, which has gone untouched for a long time. Class 0 flips one bit of that word. A control, without the library, stores the word, waits and loads it back; its class 0 flips eight bits. The table gives the fraction of trials in which the marked line sits in the cache after the call.

| core | call | class 1 | class 0 |
|:--|:--|--:|--:|
| M2 | precomputed key | 25% | 0.2% |
| | encoded key | 26% | 0.9% |
| | control, DIT on | 22% | 0.05% |
| M4 | precomputed key | 0.2% | 0.05% |
| | encoded key | 1.2% | 0.9% |
| | precomputed key, without the library's write of DIT | 10% | 0.1% |
| | encoded key, without the library's write of DIT | 9% | 0.4% |

On M2 the calls without the library's write of DIT hit about as often, in 24 and 26% of the trials of class 1. Every cell is based on some 4,000 trials, run in virtual machines under macOS 27 ([dmp.tsv](../results/dmp.tsv), joined by [join.py](../results/join.py)).

The probe is a single process whose threads evict the cache lines that hold the word during the call; hence the rates describe this arrangement rather than what another process would observe. It distinguishes the two classes and recovers no key. It was not run on M1 and does not cover ML-DSA.
