# Masked commitments

We sketch here an idea for two signers whose rejection test is divided among the individual signers: [the all-live signer](all-live.md) and [Rime on a ramp](rime-wider.md#a-ramp-key-under-an-honest-majority). It is easiest to follow after reading both.

## Reserved variance

Both signers give each nonce $`(\mathbf{y}, \mathbf{y}')`$ a public commitment $`\mathbf{A}\mathbf{y} + \mathbf{y}'`$, referred to as its *image*. Public images force the security argument to fix each of them. A nonce that has been through its test therefore needs to stay wide enough that its image appears uniform. To guarantee this, each signer holds back a *reserve*: a portion $`V_0 = 2 \cdot 1183^2`$ of its nonce's variance that is off limits to its test.

The challenge and the steering see the images only through their sum. Each signer adds masks to its image before rounding, and taken together the masks cancel to zero. This hides every individual image but keeps the sum intact, and the argument has only the summed image to fix. The signers guaranteed to be honest can then pool one reserve: when there are $`h`$ of them, each sets aside $`V_0/h`$.

- On a ramp, $`T`$ signers take part and up to $`f`$ of them may be corrupt, giving $`h = T - f`$. With 17 of 25 and 8 corrupt, $`h = 9`$, and a signer's reserve drops to a ninth of what it was.
- The all-live signer has all $`N`$ members sign, and there $`h = N - T + 1`$.

## Deriving the masks

Signers share a key pairwise, and the masks are all expanded from these pair keys. A mask must never be used twice, so each one is also bound to a fresh name:

1. One round before the request to commit, the signers each put forward a *handle*, a fresh random string from their own source, and keep it in memory only. A signer commits only on a handle of its own that stands at its place, and spends it in the same act.
2. All handles go in the request to commit. On a ramp, and only there, the request also names the signer set. Hashing the set and the handles gives the *tag*. The session's identifier hashes the tag, and later steps refuse any other set; otherwise a coordinator could cross the states of two tags.
3. A mask is expanded from its pair key, the tag and the index of the attempt.

If some honest signer never commits under a tag, the masked images of the others are uniform. If all the honest signers commit, the masked images are uniform given their sum. With [lemmas on the summed image](../../proofs/local-cores.md#4-four-lemmas), the argument then works from the summed image, the accept bits and the released response alone. It is [a sketch](../../proofs/masked-images.md#what-the-rules-secure) for static corruption and classical queries, and takes the table of the test as a premise; no such table is certified for any parameter set.

A copied or repeated handle lets a mask be used twice, and for that reason its owner is treated as corrupt. A leak of the pair keys exposes the individual images as well as the individual responses.

## Effect on the number of attempts

A smaller reserve has two effects that pull in opposite directions. More of the nonce's noise becomes available to the test, which makes the shift the test must hide shorter relative to that noise. Against this, the reserve's noise also blurred the test's error, and with less of that noise each test has to be slightly stricter. In [a model of the attempts](../../code/calc/variants/masked_images.py) the first effect outweighs the second: masked signers need fewer attempts than unmasked ones, and save more when all signers are live than on a ramp.

## Limitations

- On a ramp the tag names the signer set, so prepared commitments serve one signer set only, and one absent signer wastes them.
- A first session takes one more round, as does a ramp signer that holds no handle under the session's name.
- The masks are long hash outputs, computed locally.
- Each parameter set needs a new table for its test, and the all-live signer needs a finer pad on its score. Rime's own test is not covered.
- [The cases of dropped rules](../../proofs/masked-images.md#what-dropped-rules-give-away) are played on a toy at 3 of 4, with a dealer and ideal links, and the tables are judged in double precision. The quantum bounds of the two signers do not cover the change, and the sketch does not cover a dealt key on a ramp.

[Earned responses with matched tables](rime-earned-wider.md#matched-tables-instead-of-a-key-check) are a short-lived variant, sized for $`2^{44}`$ attempts by each party. Whether they also work with the smaller reserve that masking allows is open.

## Related work

We reuse the handles of Rime's [bound sessions](../../specs/rime.md#8-a-signing-session), carried in the request to commit and in the session's identifier. [Katsumata, Reichle and Takemure, 2024](../../references.md#krt24) use masked commitments to obtain adaptive security. Pairwise masks among ML-DSA signers also appear in [Kao, 2026](../../references.md#kao).

The session rules, their tables of inputs and the sketch are in [the file of rules](../../proofs/masked-images.md).
