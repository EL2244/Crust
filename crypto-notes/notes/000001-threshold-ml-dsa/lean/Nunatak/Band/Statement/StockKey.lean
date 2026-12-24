import Nunatak.Band.Statement.Runs
/-! # A rate in the mean over keys

The rates of `Statement.Rate` and `Statement.Runs` rest on the calm share, a premise on the key and the hash. This file states two
numbers with no such premise. Draw ExpandA as a uniform table from seeds to matrices, apart from the hash `H`, and let the message
be a function of `ρ` and `t₁` alone, fixed before the table is drawn. Then for every `H` the calm share has a mean of at least 0.035
over the table, the seed and the key (`CalmMean`, with `CalmTie` for the quantity), and one honest run after key generation signs
with chance at least 0.023 (`StockKeyRate`).

**How the numbers arise.** Let `D` be the sum of `|c t₀|` over the 1,536 coefficients, in the mean over `w₁` (`meanSize`). Over the
table, `t` is uniform but for a share of at most `256/9^5` of the keys, which is a step of the proof and no claim. For a uniform `t` and a challenge that reads `t₁` alone, the
mean of `D` is at most 20,650,000, which is under 13,445 a coefficient (`SizeMean`). Markov's bound at the limit 21,504,000 of a
calm challenge gives `1 - 20,650,000/21,504,000 - 256/9^5 > 0.035`. The rate does not pass through the calm share, since `CalmMean`
with `HonestRate` gives 0.0035 alone. It rests on a bound that is linear in `D`: an attempt passes with chance at least
`0.1683 (1 - D/24,176,640)` less `lossOf A` (`LinearPass`), and `0.1683 (1 - 20,650,000/24,176,640 - 256/9^5) - 2^-199 > 0.023`. The claims use
the mean of `D` alone and no bound on its spread, so the numbers lie far below the measured calm share of 99.5% and the computed rate of 0.174
(code/calc/variants/unsent_bits_costs.py). They hold also for a hash whose challenges have their nonzero coefficients side by side, where the spread is wide.

**A mean is no rate for a key.** An attempt passes with chance at most `0.19 + lossOf A` under each key, and the mean of
`StockKeyRate` is at most `0.19 + 2^-199` (`Witness.StockKey`). So the claim forces only about 12% of the triples of table, seed and key
(0.023 over 0.19) to sign with more than a negligible chance, and the others may almost never sign on that message. `MaySign` gives
each key a positive chance with no number.

**Premises.** The seed and the key are ideal uniform draws, with no ExpandS. The offsets come from the random oracle `𝖦`, which is
apart from `H`, so "for every hash" speaks of `H` alone. The message is fixed before the preprocessing shows `g`, where the design
(ideas/test-opened/nunatak-unsent-bits.md) prepares attempts before the message.

**What is not covered.** A given ExpandA, for which no claim gives a number. A message that is chosen with `t₀` in view, although
the game shows all of `t`. A message that reads the matrix ExpandA(`ρ`), although anyone can compute it from the public key: the
functions here have no running time, and by counting the matrix and `t₁` fix `t₀` up to `s₂`. Under some hash a message names the
challenge, and the calm share is zero at a challenge that is not calm (`Witness.shareZero`). A search with `t₀` in view finds such a
challenge for each of 56 random values (code/calc/variants/unsent_bits_costs.py, not claimed). So `CalmMean` likely fails for such messages. For `StockKeyRate` only the bound of
the proof is void there, and simulated views still pass at 0.06 to 0.16 (the same script).
Several runs under one key. The limits of `Statement.Runs` hold here too. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer ModPair Eta)
open scoped BigOperators

/-- What the fixed party names for one attempt, as in the game. -/
structure Holdings (M : Mac) where
  (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F)
  (tags : Signer → M.F)
/-- The sum of `|c t₀|` over the 1,536 coefficients, in the mean over `w₁`, for the challenge `c` of `w₁` on `μ`. -/
def meanSize (H : Bytes → Out) (mu : Bytes) (t : Vec 6 Fq) : ℝ :=
  𝔼 w1 : Vec 6 (ZMod 16), ((∑ k, |scale (cOf H mu w1) (low t) k| : ℤ) : ℝ)
/-- The mean of the calm share over the seed and the key that key generation draws. -/
def meanCalm (H : Bytes → Out) (expandA : Rho → Mat) (msg : Rho → Vec 6 (Fin 1024) → Bytes) : ℝ :=
  let W : World := .plain H expandA
  W.Pr do
    let a ← W.matrix; let s ← sample Stock.key; let w1 ← sample (unif (Vec 6 (ZMod 16)))
    let t := image a.2 s
    pure (Calm t (cOf H (fixedMu H (.of a t) (msg a.1 (high t))) w1))
/-- The chance that key generation and one honest run from the first state, with no corrupt party, end in a signature that the
stock verifier accepts and that is the one entry of the log. The fixed party `p` names its pieces of the key and its holdings
after it has seen `ρ` and `t`. -/
def signsInGame {M : Mac} (H : Bytes → Out) (expandA : Rho → Mat) (p : Party)
    (named : Key → Party → ModPair) (v : Key → Holdings M)
    (msg : Rho → Vec 6 (Fin 1024) → Bytes) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine) (m₄ : Low) : ℝ :=
  let W : World := .plain H expandA
  W.Pr do
    let a ← W.matrix; let s ← sample Stock.key
    let t := image a.2 s
    let piece := update (named (a, t)) p ((modq s.1, modq s.2) - ∑ p' ∈ univ.erase p, named (a, t) p')
    let h := v (a, t)
    let (out, st) ← (honestRun W h.roles h.X h.u h.own h.keys h.tags 0 (msg a.1 (high t)) m₁ m₂ m₃ m₄).serve
      (parties W ⟨p, false⟩ a s piece) ⟨fun _ => none, [], []⟩
    out.elim (pure False) fun σ => do
      pure ((← accepts W.hash 55 (.of a t) (msg a.1 (high t)) σ) ∧ st.log = [(msg a.1 (high t), some σ)])
/-- **The size in the mean.** For every hash, a uniform `t` and a digest `μ` that depends on `t₁` alone, the mean of `meanSize` is at
most 20,650,000. -/
def SizeMean : Prop := ∀ (H : Bytes → Out) (mu : Vec 6 (Fin 1024) → Bytes),
  𝔼 t : Vec 6 Fq, meanSize H (mu (high t)) t ≤ 20650000
/-- **A linear bound on a pass.** For every hash, matrix, short key, digest and named values, an attempt passes with chance at least
`0.1683 (1 - D/24,176,640) - lossOf A`, for `D = meanSize`. The bound is void from a mean of 15,740 a coefficient on,
and where `lossOf A` reaches 0.1683. -/
def LinearPass : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  0.1683 * (1 - meanSize H mu (image A s) / 24176640) - lossOf A ≤
    Env.closed.Pr ((·.2 ≠ none) <$> attempt (LowerBounds.Exact.fixedHash H) A s n mu)
/-- **The quantity of `CalmMean`** is the mean of `calmShare` over the seed and the key, at the digest of the message. -/
def CalmTie : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (msg : Rho → Vec 6 (Fin 1024) → Bytes),
  meanCalm H expandA msg = 𝔼 rho, (Common.mean Stock.key fun s =>
    let t := image (expandA rho) s
    .ofReal (calmShare H t (fixedMu H (.of (rho, expandA rho) t) (msg rho (high t))))).toReal
/-- **The calm share in the mean.** For every hash and every message that reads `ρ` and `t₁` but not the matrix, over a uniform table
in place of ExpandA, the mean calm share is at least 0.035. -/
def CalmMean : Prop := ∀ (H : Bytes → Out) (msg : Rho → Vec 6 (Fin 1024) → Bytes), 0.035 ≤ 𝔼 expandA, meanCalm H expandA msg
/-- **A number in the mean over keys.** For every hash and every message that reads `ρ` and `t₁` but not the matrix, over a uniform
table in place of ExpandA, one honest run after key generation signs with chance at least 0.023. It bounds no single key. -/
def StockKeyRate : Prop := ∀ (H : Bytes → Out) (M : Mac) (p : Party) (named : Key → Party → ModPair)
    (v : Key → Holdings M) (msg : Rho → Vec 6 (Fin 1024) → Bytes) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine)
    (m₄ : Low), 0.023 ≤ 𝔼 expandA, signsInGame H expandA p named v msg m₁ m₂ m₃ m₄
end Nunatak.Band.Protocol
