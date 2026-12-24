import Ml87.Glaze.Groups.Proof.Pool.Plan
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Flat` for keys on small groups.
/-! # One host for all layers -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β σ : Type} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))

/-- The coins over the base. -/
def lower (priv set split : Bool) := under (base C priv set) (coinLayer (R := Rest.Ans) C split)
/-- All layers below the caller. -/
def flat (Qa : ℕ) (priv set split : Bool) : (x : Mid Γ) → Up Γ × CoinSt Γ × BaseSt Γ → PMF (x.Ans × Up Γ × CoinSt Γ × BaseSt Γ) :=
  under (lower C priv set split) (upper ν C Qa)
theorem mean_run (Qa : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) (φ : End Γ α → ℝ≥0∞) :
    mean (run ν C Qa priv set split D) φ = mean (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) fun K =>
      mean (lawWith (flat ν C Qa priv set split) D ({}, {}, { K := K }, {}, {})) fun r => φ (((r.1, r.2.1), r.2.2.1), r.2.2.2) := by
  rw [run, mean_bind]
  refine mean_congr _ fun K _ => ?_
  rw [mean_lawWith_serve, mean_lawWith_serve]; rfl
theorem paid_members {Q : Type} {R : Q → Type} {c : Q → ℕ} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (h : ∀ i, Paid c (f i) 0) :
    Paid c (forMembers S d f) 0 := Paid.each fun i => by split <;> [exact h i; trivial]
/-- What the lines of the table have in common. -/
theorem lines_facts : ∀ L ∈ lines, 2 ≤ L.K ∧ L.K ≤ 306 ∧ L.T ≤ L.T' ∧ 5 ≤ L.T ∧ L.T' ≤ L.N ∧ L.N ≤ 25 := by decide +kernel
theorem K_pos (h : Γ.OnLines) (B : Order Γ) : 2 ≤ B.K := (lines_facts _ (h.2 B.row)).1
theorem K_le (h : Γ.OnLines) (B : Order Γ) : B.K ≤ 306 := (lines_facts _ (h.2 B.row)).2.1
theorem N_le (h : Γ.OnLines) : Γ.ρ.N ≤ 25 := (lines_facts _ (h.2 0)).2.2.2.2.2
theorem N_ge (h : Γ.OnLines) : 5 ≤ Γ.ρ.N := let f := lines_facts _ (h.2 0); f.2.2.2.1.trans (f.2.2.1.trans f.2.2.2.2.1)

end Glaze.Game.Joined.Hybrid
