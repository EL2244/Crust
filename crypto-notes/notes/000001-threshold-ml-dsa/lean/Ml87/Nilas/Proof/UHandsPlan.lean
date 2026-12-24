import Ml87.Nilas.Proof.UHandsGame
-- A copy of `Nilas.Proof.UHandsPlan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the plan

On the left run `u` is no target and defers its secrets; on the right it is a target. `ShortLived.on_le_win` gives the step from
the left game to the right one, with the left lost when its flag is lost and the right won when its flag is a clash.
* `OffStep`: a move that does not concern run `u` keeps `Same`, or makes the right win.
* `OnStep`: a move of run `u` does the same.
* `Starts` and `Ends`: the first steps meet `Same`, and the verdicts agree. -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-- The move does not concern run `u`. -/
def Off (u : ℕ) : Move P I → Desk P I U → Prop
  | .offer .., d => d.s.2.next ≠ u
  | .open ℓ .., _ => ℓ ≠ u
  | .commit ℓ, _ => ℓ ≠ u
  | .finish ℓ _, _ => ℓ ≠ u
  | .reveal ℓ .., _ => ℓ ≠ u
  | .answer ℓ .., _ => ℓ ≠ u
  | .corrupt p, d => ∀ r, d.s.2.runs u = some r → r.p ≠ p
  | _, _ => True
/-- The right game is won: a clash, in a group. -/
def Good (n : ℕ) (e : Desk P I U × Signers P) : Prop := e.1.flag = .clash ∧ ∃ g ∈ groups n, e.1.grp = some g
/-- What a step must give, for the step's left and right laws. -/
def Follows (n u : ℕ) (γ : (z : All P I) → All.Ans P I z) {ρ : Type} (p : PMF (ρ × Desk P I U × Signers P))
    (p' : PMF (ρ × Desk P I U × Signers P)) : Prop :=
  ∀ (F F' : ρ × Desk P I U × Signers P → ℝ≥0∞), (∀ r s', s'.1.flag = .lost → F (r, s') = 0) →
    (∀ r t', Good n t' → F' (r, t') = 1) → (∀ r s', F (r, s') ≤ 1) →
    (∀ r s' t', Same n u γ s'.1 t'.1 s'.2 t'.2 → F (r, s') ≤ F' (r, t')) → avg p F ≤ avg p' F'
variable (P I U) in
/-- A move that does not concern run `u`. -/
def OffStep : Prop := ∀ (W : Widths) (n u : ℕ) (γ : (z : All P I) → All.Ans P I z) (x : Move P I)
  (eL eR : Desk P I U × Signers P), Same n u γ eL.1 eR.1 eL.2 eR.2 → Off u x eL.1 →
  Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) x eL)) (fixed γ (stepAtL P I U W ∅ u u (u + 1) x eR))
variable (P I U) in
/-- A move of run `u`. -/
def OnStep : Prop := ∀ (W : Widths) (n u : ℕ) (γ : (z : All P I) → All.Ans P I z) (x : Move P I)
  (eL eR : Desk P I U × Signers P), Same n u γ eL.1 eR.1 eL.2 eR.2 → ¬ Off u x eL.1 →
  Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) x eL)) (fixed γ (stepAtL P I U W ∅ u u (u + 1) x eR))
end Nilas.U.Hands
