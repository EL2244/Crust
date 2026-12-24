import RimeEarned.Statement.NoCheck
/-! # Rime with earned responses

A party keeps no count on disk. Each process keeps, in memory, one credit for each account, which starts at 0, rises by K at an Open and falls by D for each
response. The proof on paper is proofs/rime-earned.md, and the base is RimeCapped (two counts, for one signer set and for any set).

The order of reading:
- Credit: the price, the counting lemma on credits alone, and what a party keeps beside its states.
- Game, Any: the two games, the reduction to the games under two counts, and Theorem 1 with the remarks on no credit and on a copied credit.
- NoCheck: Lemma 2, and Theorem 1 for rows with no key check.
- Keygen/Statement (beside this folder): Theorem 1 and the static parts of Corollary 1 for one signer set, with key generation on messages.
- Witness/Claims: the premises can be met, a wait and a response occur in a toy, and on credits alone the count is reached and is passed without a rule.

*What is covered.* Theorem 1 of proofs/rime-capped.md and of proofs/rime-capped-any.md holds for this form at Q = ⌊Q_a/D⌋, in the model of the base: ML-DSA-65's format, an ideal key,
typed random oracles, classical calls, static corruption, and samplers and tests as premises. The claims ask for υ = 0 and one slot for each attempt, and need
neither η = 0 nor C ≥ max(K, 4D), which serves progress alone. **Q_a is a count of the game. No party stops at it, Open needs no approval, and nothing is claimed
on runs that pass it.** Rationed shows that the condition is idle for an adversary whose callers together send each
party at most Q_a/K requests for Open. A win also asks for at most cp copied credits.

*What the bound rests on.* It is the bound of the base, with its limits (RimeCapped/Statement.lean): MLWE, which is ML-DSA-65's own instance on stock pieces and an
assumption of its own on grid pieces (rung 3, with a distinguisher that is a formula), and SelfTargetMSIS with two hash calls, times M/(M - 1) in the released win.
It stays above (Z + 1) 2^-130. Calls of H are counted for the solver of SelfTargetMSIS and for the distinguisher on stock pieces (Hosts), and work is not. The released win excuses each input whose flag was sent set, answered or not, and
a wait leaves such inputs by design.

*What the model with an ideal key assumes* (Keygen/Statement says what differs there). No state is copied: a copy sets a credit alone. Each request is one act, test and charge together. A process is a name, so a credit
starts at 0, is never loaded and passes to no other caller, and Recover and Load are not modelled. The key serves this form alone, so the suite byte and the labels
of the form are not modelled. The games hold one key. The lemma on credits alone holds many, kept apart by type, and Counts is its form in the games.

*Beside proofs/rime-earned.md.* The base counts all moves where that file counts Commits, and a Respond on a list becomes up to four moves, so the bound is read at
4 n moves. Theorem 1 is joined at κ₀ = 130, the value of all rows of section 6, since the base has this number in its definitions. The two lemmas on pieces and
rests hold for each κ₀. The joined bound for rows with no check rests on the base's lemmas (lean/RimeCapped/Statement/Lemmas.lean, and
lean/RimeCapped/Statement/Any/Bound.lean for any set) at n_c = 0 and takes only the term for (E2) from the lemmas on pieces and rests. It keeps
p_Z = 2^(130 + ℓ_c) π̄(ν_Z) with no cut at 1, has the term for (E2) beside ε_good, and keeps the premise σ_b ≥ 1 of Fit in the latter file for any signer set. So the last clause of
Lemma 2 is shown for the lemma on rests alone, and rows 12 to 16 of section 6 fail this premise too.

*Rows.* No row of section 6 is a row here, since all take levers. The bound in numbers (Figures) is for any signer set with a key check, at ten rows of
specs/rime-capped-any.md. None of the eight rows of specs/rime-capped.md for one signer set has υ = 0, and none of the 27 rows of these two files is without a
check. So Theorem 1 for one signer set and both
claims with no check have no figure. Witnesses show rows of the real size, with values of our own, at which their
factor exp(Λ/a) is small (FreeFits, and Met in Keygen). With no check this is shown for any set on stock pieces and for one set on grid pieces, so the ending at
continuous errors for any set has no such witness. No session is played at a row that meets the premises. Witness/SignClaims combines a signature on a toy,
under a verifier with no limit on hints.

*What is left out.* The levers of proofs/rime-capped-levers.md, adaptive corruption, key generation on messages and Corollary 1 for any signer set, ML-DSA-87's
format, listed sets, the key on small groups, and Table 8 of proofs/rime-earned.md
(Q_a and the choices are free in each claim, and no loss is computed past a row's count). The count of Commits, the date and the names in the label of the token
guard against bytes that repeat, which the model excludes. Stored replies, the approval of a set, the duties for progress and the rate of waits are not modelled.
A response leaves whether or not it fits, and it is paid. -/
