import ExactSeeds.Statement.Standard
import ExactSeeds.Statement.Keys
import ExactSeeds.Statement.Rounds
/-! # The parties over the ideal engine, down to FIPS 204 as written

This joins `Keys.Reduces`, `Protocol.Reduces` and `Further.AsWritten`. At the top stand the parties of `Statement.Protocol`, with many runs of an
ideal key generation. At the bottom stands a written forger against ML-DSA-65 as the standard computes it, with `t₁` alone in the
public key. `Statement.Standard` says what the terms are. The text is section 6 of proofs/yedoma.md.

**Ideal, with terms left out.** Batches (but in `InRounds`), runs, checks, approvals and key generation are ideal, and one corrupt set and one profile
serve all keys. The error of the engine, the terms for pair keys and seeds (ML-KEM and a PRF), `2^-256` for each tested sum and streams
from AES (`2^-36` to `2^-33` over `2^64` signatures, by that section) are no part of the bound, and some are far larger than its terms. The game judges a
forgery as values, by the verifier of the games.

**Costs are not counted.** The written forger samples the coins of the rule at each spoil and at each batch of the other keys. For
`Dealing.rule` this is a conditional draw, which `Statement.Redraw` writes out line by line with no count of steps. Tests on replies are cheap for finite tables only. The step
for `t₀` takes about `2^38` further signatures and six systems of `2^47` linear inequalities. An attempt may take 489,242 calls of the hash.

**The instance to quote** is `AtDesign`. Loops shorter than `Bound.least` are not the standard's. Very short loops, one pass, or `M` under about
`2^37.5` make the bound void. `Q` counts spoiled and unused attempts too. At `Q = 5.14 · 2^64` the cap `Q + M` on requests passes `2^64`,
so by this cap `2^64` requests stand for about `2^61.6` signatures of the parties. Sizes are claimed for `f ≤ 12` and in the mean over uniform
matrices. By a computed tail the middle term is void from about `f = 30` at this count. -/
noncomputable section
namespace ExactSeeds.Further
open Finset Common Online Fips204
open Fips204.Fixed (plain toReal advantage runsOut)
open scoped BigOperators

/-- **The parties, down to FIPS 204 as written.** A forger that corrupts at most `f` holders at the start, and the coordinator, with `n + 1` runs of key
generation and `Q` attempts under each key, gives a forger of the standard with at most `Q + M` requests. -/
def Whole : Prop := ∀ (X : Xof) (b : Bound) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (strong : Bool) (Q n L M : ℕ)
    (B : Keys.Forger (plain X b) Γ ρ) (pre : Bytes) (solver : LowBits.Solver), Γ.Valid → #C ≤ Γ.f → Γ.σ.delta < 1 →
    Keys.Generates _ Γ ρ B (n + 1) → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let S := Γ.setting
  let B' := Protocol.toOnline W Γ ρ C Q (Keys.guess W Γ ρ C Q n B)
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M (toStock W S L B'))
  let derived : ℝ :=
    - advantage X b strong false F (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (Keys.game W Γ ρ C Q strong B) ≤ (n + 1) * (S.theta ^ Q * (Fixed.chance X b strong false F + derived + hidden +
    (𝔼 rho, min 1 (Q * (if strong then strongTerm S L else S.term) (matrixOf X.G b rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + M)
/-- **At the design.** The least bounds of the standard, 814 passes, `2^38` further signatures, the design's slots, `f ≤ 12` and
`5.14 · 2^64` attempts under each key. The computed terms sum to less than `2^-123`, which the term for a repeated `rnd` decides. -/
def AtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (strong : Bool) (Q n : ℕ)
    (B : Keys.Forger (plain X .least) Γ ρ) (pre : Bytes) (solver : LowBits.Solver), Γ.Valid → #C ≤ Γ.f → Γ.σ = design → Γ.f ≤ 12 →
    (Q : ℝ) ≤ 5.14 * 2 ^ 64 → Keys.Generates _ Γ ρ B (n + 1) →
  let W := plain X .least
  let S := Γ.setting
  let B' := Protocol.toOnline W Γ ρ C Q (Keys.guess W Γ ρ C Q n B)
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (toStock W S 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (Keys.game W Γ ρ C Q strong B) ≤ 1.07 * (n + 1) * (hard + premises + 1 / 2 ^ 123)
/-- **From batches in rounds,** for one key, on values and uniform residues. `Statement.Rounds` says what this game takes as given: any
dealing, batches of any size, and no cost for the simulator's draws. `Batch.Whole` is the form for many keys. -/
def InRounds : Prop := ∀ (X : Xof) (b : Bound) (Γ : Profile) (G : Batch.Program Γ.N) (Δ : Batch.Dealing G) (C : Finset (Fin Γ.N))
    (strong : Bool) (Q L M : ℕ) (B : Batch.Forger (plain X b) Γ Δ) (pre : Bytes) (solver : LowBits.Solver),
    Γ.Valid → G.Sound → G.slots = Γ.σ → G.f = Γ.f → #C ≤ Γ.f → Γ.σ.delta < 1 → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let S := Γ.setting
  let B' := Protocol.toOnline W Γ Δ.rule C Q (Batch.toIdeal W Γ Δ B)
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M (toStock W S L B'))
  let derived : ℝ :=
    - advantage X b strong false F (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (Batch.game W Γ Δ C Q strong B) ≤ S.theta ^ Q * (Fixed.chance X b strong false F + derived + hidden +
    (𝔼 rho, min 1 (Q * (if strong then strongTerm S L else S.term) (matrixOf X.G b rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + M)
end ExactSeeds.Further
