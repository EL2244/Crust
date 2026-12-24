# Key recovery from three misuses

The scripts show the three misuses from [the paper](../../paper.pdf), namely signing with one key under two parameter sets, signing with an unchecked public key that the caller passes in, and deterministic signing with a grinding counter other than the least admissible one. Each script generates keys from fixed seeds, has the misused signer produce signatures, and recovers the key, or much of it, from nothing more than the public key and those signatures. In its last case, `two_sets.py` applies the paper's countermeasure to the first misuse: the name of the set goes into the hash that derives the signer's seed.

```
python3 two_sets.py [path/to/faest-ref]            # under a minute
python3 wrong_public_key.py [path/to/faest-ref]    # under a minute
python3 second_counter.py [path/to/faest-ref]      # under a minute
```

The times are for four cores. By default the scripts sign with `../first/faest.py`. The optional argument is the same as for `../check_reference.py`: it substitutes a [build](../README.md#the-reference-code) of version 3.0.3 of the FAEST team's reference implementation. Through its default interface that implementation draws a fresh $\rho$, the signer's randomness, which stops the first attack until $\rho$ repeats, and recomputes $y$, which stops the second. The first script gets around this by calling the interface that takes $\rho$ from the caller; the second overwrites $y$ in the unpacked key. The results are the same with either signer. Fresh $\rho$ does not prevent the second attack. Even with fresh $\rho$, a key used under two sets falls outside the paper's theorems. The third script always obtains the signature with the second counter from our code. With the argument, the reference implementation makes the other signature and verifies both.

| Script | Case | Result |
| --- | --- | --- |
| `two_sets.py` | One key and message under the s and f sets, six pairs, four runs each: deterministic | Key in 24 of 24 |
| | The same secret $\rho$ for both | Key in 24 of 24 |
| | Fresh $\rho$ | 0 of 24 |
| | Deterministic, with the set's name appended to the input of $H_3$, the hash that derives the seed | 0 of 24 |
| `wrong_public_key.py` | One byte of $y$ changed per call, six f sets | Each byte in two calls, 32 to 64 calls per set: the key, or for FAEST-192 and FAEST-256 the last round key |
| | EM-128f, three bytes per call | Key in five calls, 4 of 4, after about $2^{22}$ hashes and $2^{23}$ candidate keys |
| `second_counter.py` | One message signed with the first and with the second admissible counter, twelve sets, four runs each: deterministic | Key in 48 of 48 |
| | Fresh $\rho$ | 0 of 48 |

