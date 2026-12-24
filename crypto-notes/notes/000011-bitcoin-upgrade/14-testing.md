# 14. Testing a verifier

Bitcoin's nodes must all accept exactly the same signatures, so every port of the SHRINCS verifier has to make exactly the same checks. The [specification](https://github.com/SHRINCS/shrincs-bip/blob/9a04e765197b8699ba694a9e4be7e29d257aae34/SHRINCS.md) comes with readable reference code and a test suite that tries thousands of bad inputs. We add 156 test vectors, aimed at a kind of fault that such tests can miss. Pull requests [144](https://github.com/SHRINCS/shrincs-bip/pull/144) and [170](https://github.com/SHRINCS/shrincs-bip/pull/170) propose vectors of this kind, among them one that only the digit-sum check below rejects.

## How a missing check hides

Recall the small one-time key of [Chapter 11](11-shrincs.md#a-key-that-must-sign-only-once), whose two digits must sum to 4. Its verifier does two things. It checks the sum, and it hashes the revealed links forward to see that they reach the public key. Suppose that a port forgets the sum.

The usual test corrupts a valid signature, and expects it to be rejected. It is rejected, because the damaged links no longer reach the public key. So the port passes. Yet anyone who sees a signature on (1, 3) can hash one link forward, and this port will accept the result as a signature on (2, 3).

The same happens at full size. With the digit-sum check removed from the reference verifier, all the specification's tests still pass. Anyone could then forge from a single stateful signature, in a median of $2^{39}$ hashes.

A fault need not allow forgery to do harm. A stateful signature names its one-time key by an index of up to 64 bits, although two passages of the specification say 32, and [pull request 167](https://github.com/SHRINCS/shrincs-bip/pull/167) proposes 32 throughout. The tests still pass if the verifier truncates that index to 32 bits, or does not check that it lies within the tree. A node with either fault would disagree with the others about some signature, which could split the chain.

The reference verifier has none of these faults.

## Vectors that fail only one check

To test a check, we need a signature that is right in every other way. For the digit sum, that means the true links for digits with the wrong sum. They reach the public key, so only the sum can reject them. [Faycal](https://delvingbitcoin.org/t/3454/2) made just such a vector for a variant of SHRINCS.

Most of our invalid vectors are built like this, each to break one rule. The valid ones go to the edges of what the verifier allows, such as the deepest tree and the largest index. They are all in [one CSV file](scripts/vectors/README.md), which a port can use as it is. The reference verifier and ours, in C and in Python, agree on every vector.

To see what the vectors add, we wrote 34 faulty verifiers, and ran them on the vectors and on every input that the specification's tests give a verifier ([`faults.py`](scripts/vectors/faults.py)). The tests' inputs catch 11, and the vectors catch all 34.

Since faults that we thought of are an easy test, the script also makes 975 small changes to the reference verifier and to ours in C. Of these, 131 get all the tests' inputs right, and the vectors catch 41 of those, leaving 90. Nine of them, in C, overrun a buffer and pass only because the script pads every buffer with zeros. The rest alter no result; in every case the script states why.

Another 570 changes, of [other kinds](scripts/vectors/wider.py) or to [our verifier in Python](scripts/shrincs/shrincs.py), turn up one gap. None of the 156 vectors has a field of $2^{16}$ bytes or more, so a port that stores lengths in 16 bits would pass. A second file of ten long vectors closes it. Of the 156, 22 were written for automatic changes that the other 134 let through.

---

[Contents](README.md#contents) · Next: [SHRINCS and FAEST compared](15-faest.md)
