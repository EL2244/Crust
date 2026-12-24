import RimeCapped.Levers.Statement.Any.Rows
/-! # Two counts with three levers

The specification is specs/rime-capped-levers.md, and the proof on paper is proofs/rime-capped-levers.md. The files here repeat those of RimeCapped/Statement,
for one signer set and for any T of N, with the changes of section 1 of the proof, and take from there all that reads no row.

The order of reading:
- Row: three grids, offsets from a file, candidates, fit challenges and the pick, Σ(I) with V₁° and V_W, the ledger on c'.
- Laws, Game: the rounding process place by place; Open with a file, Refine on its offsets, Sign on the pick.
- Core: offsets and scores that the caller names in time, and the front. Box, Simulator: arming, planting, the three reductions.
- Constants, Lemmas, Bound: the premises, the lemmas, the steps and Theorem 1 (Unforgeable, UnforgeableContinuous, Hosts).
- Rows: the share of fit challenges, rows 33 to 36, and the bound in numbers (Figures).
- Any/Game to Any/Rows: the same for any T of N, with arming at (g/k)/M^h for h honest signers, and rows 41 to 49. The paragraphs below hold for them too,
  with (N - T + 1) Q_a for Q_a, and with a pick released when all honest signers of a view sent its flag set.
- Witness/Claims: the premises can be met at rows 33 to 36 (Witness/Any/Claims: at rows 41 to 49), an honest run can sign on the matrix 0, a guess wins, and four of the new rules carry a step of the proof. Earned/Statement, Earned/Any/Statement: earned responses on these games.

*Wider than proofs/rime-capped-levers.md.* A file is any string. Candidates are any list that is distinct and agrees off I, and the rows take the 256 of the specification.

*Work is not counted.* Off and the score of candidates are any functions of the public key, which is the instance inside a reduction. For each attempt a reduction reads
one offset, runs the moves of candidates and the score, and runs the filters up to 2^19 + G times. All reductions draw from exact laws. They also run the
admission and the party's samplers, and the
front for one set runs up to 64 key checks of its own. Hosts counts calls of H alone. So the bound has a meaning only for
programs with a bound on their steps, as proofs/rime-capped-levers.md asks of Off.

*Beside Table 1 of proofs/rime-capped-levers.md.* The second term of Λ, the abort at ν_Z, ε₂, the flip and the solver's calls are as printed. The term Q_a 2^-500 for the rank stands in
Λ_s. Y is δ + ε₃ + flip (Adv + ε₃) beside 2 ε₃, for ε₃ = Q_a 2^-300. A table that is not even costs 2^-249. The simulator leaves an attempt unarmed if its 2^19 tries fail,
and draws the number of the planted value at Reveal.

*What is ideal.* The key is ideal, the hashes are typed random oracles, the counts are the true ones, and samplers and tests enter by premises. No claim shows that the integer
programs and samplers of the specification meet them, and no tie carries the rows to these premises. A state keeps the bytes of its file, as in the proof. The specification keeps the name and looks the file up
again, which costs a collision that is not claimed here. On grid pieces the bound ends at MLWE with a rounded secret or with continuous errors, an assumption of its own at the
widths of the rows, with a distinguisher that is a formula. SelfTargetMSIS has the form with two hash calls.

*What is not covered.* The win is read at one honest party that is fixed and never corrupted, or for any T of N at T - 1 corrupt parties that are fixed at the start. The released win excuses each pick whose flag was sent set, answered or not, and
each further signature at its input. The term for the key check keeps the bound above (Z + 1) 2^-130, over the pass rate for one set. No claim gives a rate of passed checks. All thirteen rows have grid pieces, V₁° = V₁ and one
fixed coefficient, so a small row of our own, and none of the specification, shows the premises on stock pieces, with V₁° < V₁ and two fixed coefficients. None shows three. Left out are Corollary 1, key
generation on messages with its terms and runs, the ways of keeping counts, the case M = 1, a basis, a third stage, quantum calls and rates of success. -/
