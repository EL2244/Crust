import Ogive.Statement.Three.Front
/-! # Theorem 1, for an ideal key and ideal pools, and the steps that lead to it -/
noncomputable section
namespace Ogive.Three
open Classical Finset Function Common Real
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (wide Good ec onCoset)
open AllLive (Filter)
open RimeCapped (coin)

/-- The choices of the proof: the order α, the range, the cut and the upper tail of the known counts. -/
structure Choice where (α : ℝ) (low high cut top : ℤ)
/-- The conditions on a row. The condition on V at which the draws of Sample fit is part of the premise on draws. -/
structure Fit (ρ : Row) (κ : Choice) : Prop where
  sizes : ρ.g ≤ 4 ∧ ρ.lo < ρ.G ∧ 2 * 1183 ^ 2 ≤ ρ.V ∧ 2 ≤ κ.α
  range : -(ρ.lo : ℤ) ≤ κ.low ∧ κ.high ≤ ρ.hi ∧
    chance (ρ.normalCount 3) (· < κ.low) ≤ 1 / 2 ^ 200 ∧ chance (ρ.normalCount 3) (κ.high < ·) ≤ 1 / 2 ^ 200
  tails : chance (ρ.normalCount 2) (· < κ.cut) ≤ 1 / 2 ^ 200 ∧ chance (ρ.normalCount 2) (κ.top < ·) ≤ 1 / 2 ^ 200
  pad : Row.D₂ ^ 2 < ρ.ζ * ρ.B ^ 2
  weights : ρ.weight 1 κ.cut ^ κ.α - 1 < 2 ^ 130 ∧ 1 / 2 ^ 70 < ρ.omega κ.α κ.cut
  rates : 0.008 ≤ ρ.rate 1 κ.top ∧ 0.008 ≤ ρ.rate 3 0
  bound : ρ.B < 0.14
  grid : ρ.Gridded
/-- The divergences of a piece, a nonce and a count, and the excess ε_E. -/
structure Errors where (piece nonce count kit : ℝ)
/-- The premise on draws. The last part serves the step from exact scores to the streams of known groups. -/
def Near (Γ : Setting) (δ : Errors) : Prop := Γ.D.Near Γ.ρ δ.piece δ.nonce ∧ Γ.D.Scores Γ.ρ δ.count δ.kit ∧ δ.nonce + δ.count ≤ 1 / 2 ^ 70

/-! ## Lemma 4 -/
section
variable (ρ : Row) (κ : Choice) (kit : PMF ℕ) (A : Mat) (c : Challenge) {h : ℕ} (X : Fin h → Pair) (n' : ℤ)
/-- What an attempt shows: the values of h hidden nonces, and their nonces if it passes. -/
abbrev Outcome (ρ : Row) (h : ℕ) := (Fin h → ρ.Value) × Option (Fin h → Pair)
/-- An attempt with exact draws at the challenge c, where n' is the sum of the known counts. It is none if the total leaves the range. -/
def realAttempt : PMF (Option (Outcome ρ h)) := do
  let y ← each h fun _ => ρ.exactNonce A; let n ← each h fun g => ρ.exactCount (y g) c (X g); let E ← kit
  let total := n' + ∑ g, n g
  pure (if κ.low ≤ total ∧ total ≤ κ.high then
    some (fun g => ρ.value (image A (y g)), if ρ.verdict E 0 ((total : ℤ) + ρ.lo) = 1 then some y else none) else none)
/-- The law 𝒬: uniform values, a pass with the chance p / wt, and then each nonce on its coset around -c x_G. -/
def idealAttempt : PMF (Outcome ρ h) := do
  let v ← unif (Fin h → ρ.Value); let b ← coin (ρ.rate h n')
  let y ← each h fun g =>
    onCoset A (wide 1 ρ.V (fun e => -(scale c (X g).1 e : ℤ) / 3, fun e => -(scale c (X g).2 e : ℤ) / 3)) (ρ.point (v g))
  pure (v, if b then some y else none)
end
/-- **Lemma 4 (one attempt),** for one hidden group and for three, at each challenge that the filter admits. -/
def OneAttempt : Prop := ∀ ρ κ, Fit ρ κ → ∀ (h : ℕ) (n' : ℤ), ρ.pass h n' + ρ.miss h n' = ρ.weight h n' ∧
  ∀ (kit : PMF ℕ) (εE : ℝ) A o (X : Fin h → Pair), 0 ≤ εE → (∀ k, kit k ≤ .ofReal ((1 + εE) * ρ.idealKit k)) → Good A →
    Filter (sampleInBall o) → (∀ g, ρ.Passes (X g)) → ∀ x, realAttempt ρ κ kit A (sampleInBall o) X n' (some x) ≤
      .ofReal ((1 + εE) * ec ^ h * ρ.weight h n') * idealAttempt ρ A (sampleInBall o) X n' x

/-! ## The terms -/
section
variable (Γ : Setting) (κ : Choice) (δ : Errors) (Qh : ℕ)
/-- Collisions and late preimages, guesses of sd, and guesses of keys of streams, pieces of coins and seals. -/
def frontTerm : ℝ := 7 * Qh ^ 2 / 2 ^ 513 + Qh / 2 ^ 384 + 7 * Qh / 2 ^ 256
/-- The price of uniform masks, at the order 2^24. -/
def maskLoss : ℝ := 6 * Γ.Qa * 640 / 2 ^ 95
def εA : ℝ := 1 / 2 ^ 219 + 1 / 2 ^ 540
def Λs : ℝ := δ.piece + 3 * Γ.Qa * (δ.nonce + δ.count)
def ε₂ : ℝ := Γ.Qa * (Qh + 2 ^ 12 * Γ.Qa) / 2 ^ 830
def εcut : ℝ := 4 * Γ.Qa / 2 ^ 200
def ε₃ : ℝ := Γ.Qa / 2 ^ 197 + if Γ.ρ.L = 0 then 0 else (2 ^ 20 * Γ.Qa / 2 ^ 700 : ℝ)
/-- ε_core, for the advantages key against MLWE and target against SelfTargetMSIS. The factor 1.01 carries Ω from exact scores to the streams. -/
def coreTerm (key target : ℝ) : ℝ := ε₂ Γ Qh + εcut Γ + ((1 + δ.kit) * ec ^ 6) ^ Γ.Qa * (1 + 1.21 * (1.01 * Γ.ρ.omega κ.α κ.cut)) ^ (Γ.Qa / κ.α) *
  (ec ^ (2 * Γ.Qa) * (key + target + ε₃ Γ)) ^ (1 - 1 / κ.α)
def coreBound (key target : ℝ) : ℝ := εA + exp (Λs Γ δ) * coreTerm Γ κ δ Qh key target ^ (1 - 1 / 2 ^ 14 : ℝ)
def bound (key target : ℝ) : ℝ := frontTerm Qh + exp (maskLoss Γ) * coreBound Γ κ δ Qh key target ^ (1 - 1 / 2 ^ 24 : ℝ)
variable {Γ} (B : Core.Caller (model Γ))
/-- The advantages of the two reductions. On stock pieces both are instances of ML-DSA-65. -/
def keyTerm : ℝ := World.rom.mlwe Γ.ρ.dist.exact (Core.toKey B)
def targetTerm : ℝ := World.rom.stmsis65 (Core.toTarget B)
end

/-! ## The claims -/
/-- **Lemmas 1 (a, b) and 3 (blocks, coin, and what a list shows).** A win is a win of the front against the core. -/
def FrontStep : Prop := ∀ (Γ : Setting) (𝒜 : Adversary Γ) q n, Counted 𝒜 q n →
  (game Unopened).chance 𝒜 ≤ frontTerm (hashes q n) + exp (maskLoss Γ) * (Core.game (sampled Γ)).chance (front 𝒜) ^ (1 - 1 / 2 ^ 24 : ℝ)
/-- **Games 5 and 7 to 12, and the end.** -/
def CoreStep : Prop := ∀ (Γ : Setting) κ δ, Fit Γ.ρ κ → Near Γ δ → ∀ (B : Core.Caller (model Γ)) Qh,
  (∀ a, Law.Calls Core.Call.isHash (B a) Qh) → (Core.game (sampled Γ)).chance B ≤ coreBound Γ κ δ Qh (keyTerm B) (targetTerm B)
/-- **Theorem 1,** for static corruption, with Lemma 5 for rows on a grid. -/
def Unforgeable : Prop := ∀ (Γ : Setting) κ δ, Fit Γ.ρ κ → Near Γ δ → ∀ (𝒜 : Adversary Γ) q n, Counted 𝒜 q n →
  (game Unopened).chance 𝒜 ≤ bound Γ κ δ (hashes q n) (keyTerm (front 𝒜)) (targetTerm (front 𝒜))
/-- A forgery with fewer than T corrupt or approving parties is a win. -/
def Approvals : Prop := ∀ (Γ : Setting) (𝒜 : Adversary Γ), (game Unapproved).chance 𝒜 ≤ (game Unopened).chance 𝒜
/-- The calls of the hash of FIPS 204 by the front and by both reductions. Work is not counted. -/
def Hosts : Prop := ∀ Γ : Setting,
  (∀ (𝒜 : Adversary Γ) q n, Counted 𝒜 q n → ∀ a, Law.Calls Core.Call.isHash (front 𝒜 a) (hashes q n)) ∧
  ∀ (B : Core.Caller (model Γ)) Qh, (∀ a, Law.Calls Core.Call.isHash (B a) Qh) → ∀ a t,
    Law.Calls (fun _ => true) (Core.toKey B a t) (Qh + 2 ^ 24 * Γ.Qa + 8) ∧ Law.Calls (fun _ => true) (Core.toTarget B a t) (Qh + 2 ^ 24 * Γ.Qa + 8)
end Ogive.Three
