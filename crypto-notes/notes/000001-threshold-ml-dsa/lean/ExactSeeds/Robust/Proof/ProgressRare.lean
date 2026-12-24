import ExactSeeds.Robust.Proof.ProgressRareRun
import ExactSeeds.Robust.Proof.ProgressRareLaw
/-! Progress: tables that are not calm are rare. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open scoped ENNReal

/-- The game on points as a mean over the hidden streams. -/
theorem mean_onPoints (X : Setup) (E : Rho → Mat) {α : Type} (B : X.G.Caller X.ρ (.plain X.H E) α) (F : Ends X.ρ α → ℝ≥0∞) :
    mean ((World.plain X.H E).env.law (X.G.onPoints X.ρ _ X.cap X.a X.s B)) F = mean (unif X.G.Streams) fun μ =>
      mean (lawWith (ro X.G.uniform) (B.serve (real X μ) (realStart X)) fun _ => none) fun r =>
        F (r.1.1, r.1.2.2.1.signed, r.1.2.2.1.given, r.1.2.2.1.values) := Rare.mean_onPoints X E B F
theorem calm_rare (X : Setup) (μ known : X.G.Streams) {α : Type} (B : Planner X α) (h k : ℕ)
    (hh : (traced X B).Calls (fun | .inl (.inr _) => true | _ => false) h) (hk : (traced X B).Calls Sum.isRight k) :
    mean (lawWith (ro X.G.uniform) ((traced X B).serve (real X μ) (realStart X)) fun _ => none) (fun r => ind (¬ Calm known r.1.1.2.drawn r.2)) ≤
      ((h + k * (X.Γ.N + X.G.depth + 4) : ℕ) : ℝ≥0∞) * ∑ c, 29 / (Fintype.card (X.G.K c) : ℝ≥0∞) +
        5 * ((h + k * (X.Γ.N + X.G.depth + 4) : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card X.G.Dg := by
  have k' : k ≤ h + k * (X.Γ.N + X.G.depth + 4) := (Nat.le_mul_of_pos_right k (Nat.succ_pos _)).trans (Nat.le_add_left ..)
  have := Rare.run_le (μ := μ) (known := known) (s := realStart X) (Q := h + k * (X.Γ.N + X.G.depth + 4)) B hh hk Rare.Good.start
    (by simp [Tab.size, Tab.dom]) (by simpa [Trace.start] using k')
  refine (mean_ind_mono _ fun r _ n g => n g.calm).trans (this.trans ?_)
  generalize h + k * (X.Γ.N + X.G.depth + 4) = Q at k' ⊢
  rw [Rare.perCall, Rare.perOffer, mul_add, add_assoc, ← add_mul, ← mul_div_assoc]
  refine add_le_add le_rfl (ENNReal.div_le_div_right ?_ _)
  exact_mod_cast (by nlinarith : (Q + k) * (2 * Q) ≤ 5 * Q ^ 2)
end ExactSeeds.Robust.Proof.Progress
