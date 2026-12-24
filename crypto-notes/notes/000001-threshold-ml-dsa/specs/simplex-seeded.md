# Lists with a side half: the pair

The pair, specified on this page, is a certificate scheme composed of two certificate schemes so that each vote and each certificate carries both a list of ML-DSA votes and a side half. The page gives the five algorithms of the scheme, how its bytes are ordered and the checks a node performs on it, in the way [simplex-prepared.md](simplex-prepared.md) uses them. The main half is specified in [lists of ML-DSA votes](simplex-lists.md). The side half is any certificate scheme with the same five algorithms, such as [Varve's fields](simplex-prepared.md#3-votes-certificates-and-leaders), whose `Form`, like that of lists, verifies each pending half, returns the verdicts if one fails, and else assembles. The signatures of a side half have a fixed length, and its certificates show their own end. [commonware/seeded](../commonware/seeded/README.md) holds the code, and [proofs/simplex-seeded.md](../proofs/simplex-seeded.md) the claim and its proof.

## 1. Parameters

| Name | Value |
|-|-|
| $`N`$, $`f`$, $`T = N - f`$ | as for lists; under a pair one ordered committee serves both schemes |

## 2. The pair

A *pair* is the product of two certificate schemes, a *main half* and a *side half*. The main half is the list scheme.

A vote's signature is `side || main`, and so is a certificate. Neither half signs the other. The keys and coins of the side half are drawn independently of the vote keys, so that none of them follows from a vote key or its seed, and no vote key follows from them. No step, in the algorithms or in the checks below, tests this. Except for a first key, Varve's secret and the seed of the vote key are the two halves of one Draw, which costs [one PRF term for each draw](../proofs/simplex-terms.md#1-the-model).

    Sign(subject):
    1. side = Side.Sign(subject); if there is none, return none
    2. main = Main.Sign(subject); if there is none, return none
    3. return side || main

    VerifyVote(i, subject, side || main):
    1. return Main.VerifyVote(i, subject, main) and Side.VerifyVote(i, subject, side)

    VerifyCertificate(subject, side || main):
    1. return Main.VerifyCertificate(subject, main) and Side.VerifyCertificate(subject, side)

    Assemble(votes):                      # votes on one subject that passed VerifyVote or are the node's own
    1. return Side.Assemble(side halves) || Main.Assemble(main halves)

    Form(subject, pending, verified):     # Commonware's optimistic_assemble
    1. a = Main.Form(subject, main halves); b = Side.Form(subject, side halves)
    2. if both succeeded, return b || a
    3. for a half that succeeded, verify its pending halves now; a half that failed has its verdicts
    4. name each signer that failed in a half, accept each pending vote of another signer that passed in both,
       and return these verdicts

Checks that a node must make:

- Both halves order the same committee, and give the node the same index where both give it one. A pair that only checks certificates may skip this test.
- A node that lacks either key follows the chain with no vote. It still attests with a vote key that it holds. If such a node restarts on the journal of its votes in the running epoch, it keeps the role of a signer and signs no vote, since the engine stops on a journal that holds votes of a node with no such role ([test](../commonware/seeded/tests/all/restart.rs)).
- Evidence against a validator is judged on the main halves alone. A list can hold a vote whose side half is false, since nothing ties the voters of a side certificate to the list's signers, and step 2 of `Form` returns as soon as each half forms a certificate. Commonware's own check of evidence reads both halves, so the application first projects each reported fault onto its main halves ([test](../commonware/seeded/tests/all/votes.rs)).

## 3. Vectors

[formats.txt](../commonware/seeded/vectors/formats.txt) pins a vote and a certificate of a pair whose side half is a second list under other keys.
