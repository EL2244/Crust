import EarnedProperties.Statement.Falls
import EarnedProperties.Statement.FallsAny
import EarnedProperties.Statement.Copies
import EarnedProperties.Statement.Ledger
/-! # Rime with earned responses: falls, copies and the ledger

Three further claims on RimeEarned, which is read first. They follow Theorem A1 and Lemma C1 of proofs/rime-earned-properties.md, and Proposition 5 (b) of
proofs/rime-earned.md. Witness/FallsClaims and Witness/CountsClaims hold the plays and controls.

- Falls, FallsAny: adaptive corruption with no erasure, by a guess of T - 1 parties, for one signer set (kind 1) and for replicated pieces (kind 2).
  Keygen/Statement carries kind 1 to key generation on messages.
- Copies: the count of answered pairs of a token and an attempt, and of responses, when processes and states are copied.
- Ledger: two inequalities between the untested share, the widths and the budget of a row.

*Falls: what is covered.* Part (a) and its case of part (c) in kinds 1 and 2, and part (b) in kind 1, on the static bounds of RimeEarned (Theorem 1 and Lemma 2) with their models,
assumptions and limits: ML-DSA-65's format, typed random oracles, classical calls, no lever. The union over sets reads no premise on the row. A fall shows the store, all states, counts and
credits, and each call that the party ever made, and it opens F under each key that the party holds. **A party also counts against e once more than Q_a attempts passed Open there or a
credit of it was copied (in kind 1, more than cp credits). No party enforces Q_a and Open needs no approval, so any caller can use up e with requests alone, and
nothing is claimed after that** (Rationed says which callers do
not). The game of proofs/rime-earned-properties.md counts a request that would pass, so C is never larger here.

*Falls: what the model assumes.* The key is ideal and dealt: pieces and the noises of estimates are independent draws, and all images show at once. F under each
name is a random function with no key. So
no term pays for a guess of a key of F, a seed or a box, and such terms would pay the factor too (section 3 of that file puts them near 2^-100 at 17 of 25,
above the floor here). Falls inside key
generation, places with keys of their own, R₀, Q_run and Q_g are not modelled in these two files (Keygen/Statement has them for kind 1). The other ways to break a premise (a copied, restored or changed state, chosen or shown
bytes) are no moves. The game of proofs/rime-earned-properties.md counts them as falls, and no claim on falls covers them. The game here still serves requests to a fallen party.
Moves are counted in all, where that file counts Commits at each party, and the bound reads the calls that the layer makes for the parties inside it. The work of a layer is not counted
(the searches of T - 1 parties in kind 1, and the images of all pieces but one in kind 2).

*Falls: what is left out.* Kind 3, part (b) for any set with Lemma A2, the forms under two counts, and the lower bound (Theorem A3), so no claim says that the factor is needed. No row of
Tables A1 and A2 is covered. One set has no figure, and no specified row for one set meets its premises, since each has a ledger (the row of RimeEarned.Wit.FreeFits, read for
one set, meets those with no check with small leading terms; at the row of NineFits the bound is above 1). All terms pay the factor, so the bound stays above the
factor times (Z + 1) 2^-130, and an advantage loses the bits of the factor.

*Copies.* Two responses on one pair count once among the pairs and twice among the responses. The claims say nothing on forgeries: a copied state can give the key away. Steps are whole, so
a step under way at a copy is read as in section 4 of proofs/rime-earned-properties.md. The guards and the bound form are not modelled.

*Ledger.* The claim binds the proofs in proofs/rime-capped.md and proofs/rime-capped-any.md, and is no attack. It bounds widths, and forces a small untested
share only where its r is far under 1 (see its header). The ledger of proofs/rime-capped-levers.md, part (a) of Proposition 5 and the prices in attempts and
bytes are left out, and no claim says that honest runs reach Q. -/
