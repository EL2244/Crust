# Theorems of this folder

Design or topic: Other signers with a wrapped response.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`claim`](Main.lean#L7) | [`Claim`](Statement.lean#L326) | A shared lemma, with content only where an instance's parts are cheap programs and its masks make MLWE hard: if at most N attempts are drawn afresh and meet Masks, Uniform, Fit and Rare, a classical forger on a message that no attempt took gives a forger of hedged stock ML-DSA-65 with t given and L >= 6 passes, up to one MLWE term at the masks' distribution per attempt, N E min(1, 7/4 fine) for the matrix and N 2^-299. | 607 |
| [`full'`](Main.lean#L8) | [`Full`](Statement.lean#L334) | For attempts drawn afresh, the premises Masks, Uniform, Fit and Rare carry over to the preprocessing that shows each whole view at its message and each accepted signature at its opening, so the shared lemma bounds that game too. | 308 |
| [`asks'`](Main.lean#L9) | [`Asks`](Statement.lean#L337) | The lemma's forger of the stock signer asks for at most one signature for each attempt. | 502 |
| [`gyre_claim`](Proof/Gyre.lean#L105) |  | Instance: for Gyre's preprocessing, built from the programs of Gyre's online statement, a classical forger with at most N fresh attempts gives a forger of stock ML-DSA-65 with t given and L >= 6 passes, up to one MLWE term at Gyre's masks per attempt, N terms for the matrix and N 2^-299; this is the wrapped game, and Gyre.Online.unforgeable bounds Gyre's own. | 643 |
| [`nunatak_meets`](Witness/Instances.lean#L19) | [`Masks`](Statement.lean#L133) | Instance: the two-of-three signer's preprocessing, whose parts are the programs of its statement, meets the four premises at the real parameters. | 432 |
| [`nunatak_detached`](Witness/Instances.lean#L40) | [`MaskPhase`](../Nunatak/Proof/Plan.lean#L32) | Instance: in the two-of-three signer's detached game, where each further attempt on a nonce redraws its hidden piece with the same rounding, a classical forger with at most N attempts gives a forger of stock ML-DSA-65 with t given and L >= 6 passes, up to one MLWE term per attempt, N terms for the matrix and N 2^-299; kept nonces cost two more MLWE terms an attempt, by another claim. | 669 |
| [`nunatak_signs`](Witness/Instances.lean#L25) |  | Witness: under every hash, matrix, short key, named values and message, an attempt of the two-of-three instance can give a signature, and each one that it gives is accepted by the stock verifier. | 435 |
| [`full_shows`](Witness/Instances.lean#L44) |  | Witness: in the preprocessing that shows all, what an accepted attempt opens holds its signature. | 74 |
| [`winnable`](Witness/Play.lean#L85) | [`Starts`](Statement.lean#L253) | Witness: for every preprocessing, hash and ExpandA, a forger with no bound on its work starts N attempts and wins the game with probability one. | 398 |
| [`leaky_gyre`](Witness/Controls.lean#L85) | [`Masks`](Statement.lean#L133) | Control: Gyre's preprocessing with a short key added to what each accepted attempt opens meets the four premises, since its Fit finds the key by search. | 380 |
| [`bare_all`](Witness/Controls.lean#L119) | [`Masks`](Statement.lean#L133) | Control: a preprocessing with no masks, which shows s2 in every view and never signs, meets the four premises. | 302 |
| [`inverting_all`](Witness/Inverts.lean#L85) | [`Masks`](Statement.lean#L133) | Control: a preprocessing whose masks are drawn as a key of ML-DSA-65, which never signs and shows a short s2 in every true view, meets the premises Masks, Uniform, Fit and Rare of Wrapped.claim, since its view finds the masks from their image by search. | 310 |
