import LowerBounds.Generic.Dispersed.Statement.Signs
/-! # The dispersed signer

Each holder has shares of the key of a homomorphic encryption, with the key in the top coefficients, so that `f + g`
answers open `g` values at once. The circuit outputs a signature of ML-DSA-65 under a stream, whose key comes from the
tokens of `T` approvers. An answer needs no approval. The files state sections 1 to 4 of proofs/generic-dispersed.md, with its numbers of theorems, lemmas, games and tests:

* `Windows`: Lemma 1, and the figures `W` and `Γ` at 17 of 25.
* `Keys`: the advantage against a keyed function, and what the proof reads of the signature scheme.
* `Wrap`: tokens, the wrap, the game on outputs in the clear, games G4 and G5, and Lemmas 3 and 4.
* `Game`: the scheme, its game in both forms and with any list of formats, games G1 to G3, and Theorem 1.
* `Signs`: Combine and Lemma 2.

The adversary is classical, names its corrupt parties before the set-up, and asks for answers and tokens in any order and
any number of times. It wins with a valid pair that is not given, so a second signature on a signed message wins too.

**How to read the bound.** The forger of the signature scheme asks its signer on each `μ` that a holder answers, approved or
not. So the premise is strong unforgeability, and the adversary raises `Qm` with no approval. After G3 each wrapped output
is free, so the quorum `T` rests on the wrap and on the keyed functions alone, with the factor `(1 + ε + c) Qm` on the
stream. The core is on rung 1 of security/ladder.md. Advantages of decision problems carry a sign. The general claims have content only for a
signer whose output depends on its coins: for a signer that ignores them, or under a constant hash, the term for
collisions can take the whole bound. `Standard` fixes the hash and the signer. That signer is the standard's own at loop bounds of
`Bound.least` or more, and a valid pair in the format of HashML-DSA does not win its game.

**Cost.** Time is not modelled. Every reduction evaluates the circuit under encryption for each answer, as an honest holder
does. The encryption, the keyed functions, the hash and the encodings are parameters with no cost, so the claims have
content for efficient parameters alone. If honest work is not charged to the adversary, the cost of an evaluation can empty
the term for the stream.

**What differs from proofs/generic-dispersed.md.** The bound has one term for each key in place of `(2N + 1)` times the largest, `2^-256` once in place of `Qm`
times, and the flooding term over `2 Bsm + 1` in place of `Bsm`. It does not need `f < T`: with `T` corrupt
parties each message counts as signed. The reduction for `K'` makes up to `2 Qs + N + 1` calls, which is within the count of that file once a token is given. An
answer holds all polynomials, of which an answer on a subset is a part. Decoding asks for
two or more parties, and says nothing for a format with `f + g > N`.

**What is left out.** There is one key from an ideal dealer, and all parties hold its public data. So names, loads, reports,
keys of other origins and a term for collisions of names do not appear. Sets of parties are typed values, so the
refusal of a repeated or foreign member (in test A2 and in Combine) comes from the type, and a program must make it.
The encryption is a parameter: linear decryption at each scale under a bound that never fails is a premise, and its CPA
advantage stands for the terms of LWE and of the leftover hash.
Circular security can hide in this term, since the public key may hold bootstrapping keys. No instance is named for the
encryption or for the keyed functions. The witnesses use an encryption with no secrecy, and none can both decode and hide
from all programs. Each use of a key has a function of its own, and the function for noise has the noise vectors as its
range. False answers and tokens, the chance that the signer's loops end, key generation, fewer or further sharings, resharing, variants, separate committees,
adaptive corruption, quantum attackers and the form from EUF-CMA are
not stated. The claims on unforgeability ask no room for decoding and leave the encoding free, so they describe a signer
only together with `SignsValid`. -/
