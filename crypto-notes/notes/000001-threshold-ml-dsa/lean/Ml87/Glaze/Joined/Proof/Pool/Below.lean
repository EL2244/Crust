import Ml87.Glaze.Joined.Proof.Pool.Flat
-- A copy of `Glaze.Joined.Proof.Pool.Below` at the constants of ML-DSA-87.
/-! # The tosses alone below a run -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Classical
open Glaze.Game.Hybrid (Paid Ends odds)
open scoped ENNReal
variable {Γ : Setting} {α β σ : Type} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))

/-- Keys and secrets, as a layer over the tosses. -/
def others (priv : Bool) : (x : PadOp Γ ⊕ Rest Γ) → KeySt Γ × SecSt Γ →
    Prog (TossOp Γ) TossOp.Ans (Two (fun _ => Quartet) Rest.Ans x × KeySt Γ × SecSt Γ)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> sample (padHost C priv x s.1)
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> sample (keyHost C priv x s.1)
  | .inr (.inr (.inl x)), s => (fun r => (r.1, s.1, r.2)) <$> sample (secHost x s.2)
  | .inr (.inr (.inr x)), s => (·, s) <$> call x
theorem mean_base (priv set : Bool) (P : Prog (PadOp Γ ⊕ Rest Γ) (Two (fun _ => Quartet) Rest.Ans) α) (s : BaseSt Γ)
    (φ : α × BaseSt Γ → ℝ≥0∞) : mean (lawWith (base C priv set) P s) φ =
      mean (lawWith (tossHost set) (P.serve (others C priv) (s.1, s.2.1)) s.2.2) fun r => φ (r.1.1, r.1.2.1, r.1.2.2, r.2) := by
  have e := lawWith_abs (h := under (tossHost set) (others C priv)) (h' := base C priv set) (fun u => (u.1.1, u.1.2, u.2))
    (fun x u => by
      rcases x with x | x | x | x <;>
        simp only [under, others, base, lawWith_map, lawWith_sample, lawWith_call, PMF.map_comp] <;> rfl) P ((s.1, s.2.1), s.2.2)
  rw [mean_lawWith_serve, ← e, mean_map]
/-- All layers above the tosses, as one program. -/
def above (Qa : ℕ) (priv split : Bool) (D : Prog (Mid Γ) Mid.Ans α) (K : Party Γ.ρ → Party Γ.ρ → B32) :=
  ((D.serve (upper ν C Qa) {}).serve (coinLayer C split) {}).serve (others C priv) ({ K := K }, {})
theorem mean_above (Qa : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) (φ : α → TossSt Γ → ℝ≥0∞) :
    mean (run ν C Qa priv set split D) (fun e => φ e.1.1.1 e.2.2.2) = mean (Common.unif _) fun K =>
      mean (lawWith (tossHost set) (above ν C Qa priv split D K) {}) fun r => φ r.1.1.1.1 r.2 := by
  rw [run, mean_bind]
  exact mean_congr _ fun K _ => mean_base ..


end Glaze.Game.Joined.Hybrid
