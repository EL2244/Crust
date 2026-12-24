import Ml87.Glaze.Game.Statement.Signing
import Ml87.Glaze.Game.Proof.Honest.Passing
import Ml87.Glaze.Game.Statement.Draws
import Ml87.Glaze.Common.Smoothing.Proof.Kernel
-- A copy of `Glaze.Game.Proof.Signing.Plan` at the constants of ML-DSA-87.
/-! # The rate of signing: the steps -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest Classical Real Prem Run
open Finset hiding image pi
open scoped ENNReal Matrix

/-! ## Pinned coefficients -/
/-- At most one place of the first part and 140 of the second, with at most 30 in one polynomial. -/
def FewPlaces (P : Finset Smoothing.Ix) : Prop := #{p : Fin 7 × Fin 256 | .inl p ∈ P} ≤ 1 ∧ #{p : Fin 8 × Fin 256 | .inr p ∈ P} ≤ 140 ∧
  ∀ r : Fin 8, #{i : Fin 256 | .inr (r, i) ∈ P} ≤ 30
/-- The dual sum stays small when few places are left out. -/
def Thin (A : Mat) : Prop := ∀ P, FewPlaces P → ∑ a : Fin 8 × Fin 256 → Fq, ∏ i with i ∉ P,
  Smoothing.th (Smoothing.dualVar (Smoothing.blocks (105000 ^ 2) (240 ^ 2) i)) (((Smoothing.barA A)ᵀ *ᵥ a) i) - 1 ≤ 2⁻¹ ^ 16
def ThinMostly : Prop := mean (Common.unif Mat) (fun A => ind ¬ Thin A) ≤ 2⁻¹ ^ 25
def Few (J : Finset (Fin (8 * 256))) : Prop := #J ≤ 140 ∧ ∀ r : Fin 8, #{i ∈ J | i.divNat = r} ≤ 30
/-- The image of a Gaussian pair is nearly uniform and independent of the coefficients at few places. -/
def Pinned (A : Mat) : Prop := ∀ (σ : ℝ × ℝ) (u : RealPair) (K : Finset (Fin (7 * 256))) J (Φ : Pair → ℝ≥0∞) t,
  105000 ≤ σ.1 → 240 ≤ σ.2 → #K ≤ 1 → Few J → (∀ y y' : Pair, (∀ j ∈ K, y.1 j = y'.1 j) → (∀ i ∈ J, y.2 i = y'.2 i) → Φ y = Φ y') →
  Within (.ofReal (1 + 2⁻¹ ^ 14)) (mean (around σ u) fun y => ind (image A y = t) * Φ y) (Common.unif _ t * mean (around σ u) Φ)
def ThinPins : Prop := ∀ A, Thin A → Pinned A

/-! ## From a coset to independent coefficients -/
/-- Near the centre, the mark changes at one place at most. -/
def Cut {β : Type} (mark : ℤ → β) (κ : ℝ) : Prop := ∃ b : ℤ, ∀ y y' : ℤ, |y - κ| ≤ 130900 → |y' - κ| ≤ 130900 →
  (y ≤ b - 3 ∧ y' ≤ b - 3 ∨ b + 3 ≤ y ∧ b + 3 ≤ y') → mark y = mark y'
def Split : Prop := ∀ A, Pinned A → ∀ (σ : ℝ × ℝ) (u : RealPair) t (β : Type) (mark : Fin (8 * 256) → ℤ → β) (E : (Fin (8 * 256) → β) → Prop)
  (L : Fin (7 * 256) → ℤ → Prop), 105000 ≤ σ.1 → 17980 ≤ σ.2 → σ.2 ≤ 23250 → (∀ i, Cut (mark i) (u.2 i)) →
  Common.unif _ t * (mean (around σ u) (fun y => ind (E fun i => mark i (y.2 i))) * (1 - ∑ j, mean (around σ u) fun y => ind (L j (y.1 j)))) ≤
    mean (around σ u) (fun y => ind (image A y = t) * ind ((E fun i => mark i (y.2 i)) ∧ ∀ j, ¬ L j (y.1 j))) +
      Common.unif _ t * .ofReal 0.003

/-! ## One attempt, for any choice of picks -/
variable {Γ : Setting}
/-- What the proofs ask of setting, set and key. -/
structure Good (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) : Prop where
  row : Γ.row #S ∈ rows
  haar : Γ.R.NearHaar
  size : #S = (Γ.row #S).T'
  check : ∀ i ∈ S, (Γ.row #S).Passes (Γ.Δ.rest d S i) (Γ.Δ.shape #S (Γ.Δ.rest d S i))
  even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2
  key : k.2 = image k.1.2 d.secret
/-- Combine returns a signature on the sum of the first parts of the nonces. -/
def Takes (k : Public) (d : Deal Γ.ρ) (p : Pick) (y₁ : Common.Vec 7 ℤ) : Prop :=
  combine k 0 p (modq y₁ + scale p.c (modq d.secret.1)) ≠ none
/-- The nonces on the cosets of the images `w`, with the weights that a pass leaves. -/
def released (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) (w : S → Common.Vec 8 Fq) (c : Chal) : PMF (S → Coef) :=
  indep fun i : S => onCoset (images k.1.2) (partyAt (Γ.row #S) (Γ.Δ.rest d S i) (Γ.Δ.shape #S (Γ.Δ.rest d S i)) c) (w i)
/-- **Combine accepts** released nonces about as often as independent coefficients. -/
def Accepts : Prop := ∀ (Γ : Setting) (S : Finset (Party Γ.ρ)) k (d : Deal Γ.ρ) (w : S → Common.Vec 8 Fq) (p : Pick), Good S k d → Pinned k.1.2 → Fit p.c →
  formatAt S k d (∑ i, w i) p ≤ mean (released S k d w p.c) (fun y => ind (Takes k d p (∑ i, (parts (y i)).1))) + .ofReal 0.0031
/-- The plain attempt, where `pick` stands for steering. -/
def trial (pick : Pad 11 → Option Pick) (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) : PMF (Prop × Option (Option Sig)) :=
  (pi fun i : S => listed (Γ.Δ.shape #S (Γ.Δ.rest d S i))).bind fun e => (tossed Γ.ρ Γ.R).bind fun ω => (Γ.row #S).coin.bind fun E =>
    (pi fun i : S => committed (Γ.row #S) k.1.2 (Γ.Δ.rest d S i) (e i) (ω i)).bind fun y =>
      ((pick (∑ i, cells (image k.1.2 (y i).2))).elim (.pure none) fun p =>
        (pi fun i : S => scored (Γ.row #S) (Γ.Δ.rest d S i) (e i).1.κ (y i).1.2 p.c).map fun θ =>
          if (Γ.row #S).InWindow (E.1 + ∑ i, θ i : ℤ) then some (if ∀ i, (e i).1.Proves (Γ.row #S) (ω i) p.c (y i).1.1 (θ i) then
            combine k 0 p (modq (∑ i, (y i).2.1) + scale p.c (modq d.secret.1)) else none) else none).map (∀ i, (e i).1.Fits, ·)
/-- **A pass releases nonces on cosets.** -/
def Releases : Prop := ∀ (Γ : Setting) (S : Finset (Party Γ.ρ)) k (d : Deal Γ.ρ) (pick : Pad 11 → Option Pick), Good S k d → (∀ x, ∀ p ∈ pick x, Fit p.c) →
  let e := exp (-((Γ.row #S).level / 1000))
  .ofReal (0.9693 * e) * mean (pi fun _ : S => inside) (fun w => (pick (∑ i, cells (w i))).elim 0 fun p =>
      mean (released S k d w p.c) fun y => ind (Takes k d p (∑ i, (parts (y i)).1))) ≤
    mean (trial pick S k d) (fun t => ind (t.2.join ≠ none)) + .ofReal (0.0069 * e) ∧
  mean (trial pick S k d) (fun t => ind (t.2 ≠ none)) ≤ .ofReal (0.98 * e) ∧ mean (trial pick S k d) (fun t => ind ¬ t.1) ≤ 2⁻¹ ^ 180

/-! ## Fresh answers -/
def pickFrom (R : Rules) (k : Public) (y o : Fin 64 → Out) (x : Pad 11) : Option Pick :=
  (R.pick k x fun j => sampleInBall (o j)).map fun j => ⟨offsetVec (R.offset k x), R.high k x j, take 64 (y j), sampleInBall (o j)⟩
/-- The attempt with fresh answers of the hash. -/
def fresh (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) : PMF (Prop × Option (Option Sig)) :=
  (Common.unif (Fin 64 → Out)).bind fun y => (Common.unif (Fin 64 → Out)).bind fun o => trial (pickFrom (Γ.rules #S) k y o) S k d
/-- The result of `B` blocks. -/
def outcome {B K : ℕ} (t : Fin B → Fin K → Prop × Option (Option Sig)) : Option Sig :=
  if ∀ b n, (t b n).1 then (List.ofFn t).findSome? fun u => ((List.ofFn u).findSome? (·.2)).join else none
/-- **Random oracles give fresh answers.** -/
def Freshens : Prop := (∀ (Γ : Setting) t k mu x, statDist ((world Γ).env.law (steered (Γ.rules t) (world Γ).hash k mu x)) (freshly (Γ.rules t) k x) ≤ 2⁻¹ ^ 370) ∧
  (∀ (Γ : Setting) (S : Finset (Party Γ.ρ)) k (d : Deal Γ.ρ) mu (F : Prop × Option (Option Sig) → ℝ≥0∞), Good S k d → (∀ t, F t ≤ 1) →
    mean (fresh S k d) F ≤ mean ((world Γ).env.law (plainAttempt S k d mu)) F + 2⁻¹ ^ 370) ∧
  ∀ (Γ : Setting) (J : Job Γ) (G : Public × Deal Γ.ρ → Prop), J.B * Γ.ρ.K < 2 ^ 16 → (∀ x ∈ (signingKey Γ).support, G x → Good J.S x.1 x.2) →
    mean (signingKey Γ) (fun x => ind (G x) * mean (each J.B fun _ => each Γ.ρ.K fun _ => fresh J.S x.1 x.2) fun t => ind (outcome t ≠ none)) ≤
      mean ((world Γ).env.law J.plain) (fun r => ind (r.2 ≠ none)) + 2⁻¹ ^ 300

end Glaze.Game.Signing
