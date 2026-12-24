# Theorems of this folder

Design or topic: Ties from Rust to the models.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`refines`](Main.lean#L6) | [`Claim`](Statement.lean#L127) | Key generation, signing and verification in Rust end on all byte strings and give the results of FIPS 204 at the code's bounds on loops, under an expanded public key assemble does so on each reduced response and refuses any other, under such a key estimate and recompute do so on each reduced response with a c_tilde of at least lambda / 4 bytes and slices w and h of at least k rows, and the calls that take the matrix and challenge from the caller give the same steps with no hash if the matrix's entries are below q and the challenge is reduced. | 6011 |
| [`parts`](Main.lean#L7) | [`Parts`](Statement/Parts.lean#L333) | Each public function of the ring, rounding, packing, encodings, samplers, sponge and hashes computes its definition under the premises printed with it. | 5746 |
| [`assembledVerifies`](Main.lean#L8) | [`AssembledVerifies`](Statement.lean#L132) | Under an expanded public key, a signature that assemble writes passes verify_mu if its commitment hash came from mu and w1. | 3222 |
| [`meetsGames`](Main.lean#L9) | [`MeetsGames`](Statement.lean#L140) | What the Rust verify_internal accepts at ML-DSA-65 on a formatted message, the algebraic verifier of the security games accepts on the same message, with SHAKE256 and the matrix of ExpandA. | 3222 |
| [`accepts`](Witness.lean#L71) |  | The Rust verifier accepts whatever the Rust signer writes under a key of keygen. | 4538 |
| [`honest_run`](Witness.lean#L109) |  | At each parameter set the translated code makes a key from a published seed, writes a signature whose SHA3-256 digest is that of a published signature, and accepts it. | 4791 |
| [`published_keys`](Witness.lean#L93) |  | At each parameter set the translated keygen, run on NIST's published seed, writes keys whose SHA3-256 digests are those of NIST's published keys. | 2657 |
| [`keys_exist`](Witness.lean#L102) |  | The premises on expanded keys hold of a pair of keys at each parameter set. | 506 |
| [`tells_apart`](Witness.lean#L129) |  | The translated verifier accepts a published signature of ML-DSA-65 and refuses it on another message. | 2622 |
| [`rebuilds_published`](Witness.lean#L210) |  | The translated assemble and assemble_for say true and write a published signature of ML-DSA-65 again from its decoded response and recomputed cells. | 3079 |
| [`externalMeetsGames`](External.lean#L40) | [`ExternalMeetsGames`](External.lean#L18) | What the Rust verify or verify_hashed accepts at ML-DSA-65 has a context of at most 255 bytes, and the algebraic verifier of the security games accepts it on the formatted message of Algorithm 3 or 5, with SHAKE256 and the matrix of ExpandA. | 3249 |
| [`gamesMeetCode`](External.lean#L60) | [`GamesMeetCode`](External.lean#L25) | On a key of 1,952 and a signature of 3,309 bytes, where SampleInBall ends within 256 bytes, the Rust verify_internal at ML-DSA-65 accepts what the algebraic verifier of the security games accepts. | 3242 |
| [`formattedApart`](External.lean#L67) | [`FormattedApart`](External.lean#L29) | For contexts of at most 255 bytes the formatted message fixes its first byte, the context and the rest, so a new pair of context and message is a new formatted message. | 10 |
| [`listedTest`](Listed.lean#L6) |  | The Rust test on listed keys says true exactly on keys of the length of the set with at most 96 coefficients of t1 at 0 or 1023. | 370 |
| [`blankRefused`](Listed.lean#L8) | [`Filled`](Statement/Listed.lean#L11) | A key whose bytes are all equal passes the test unless they are 0 or 255. | 127 |
