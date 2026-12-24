import Stateless.Steps.Proof.Realizes.TopTables
import Common.Tools.Same
/-! # A uniform table, drawn whole or as it is read -/
noncomputable section
namespace Stateless.Held
open Classical Function Common
open scoped ENNReal

section Tables
variable {Z A B α τ : Type} {V : Z → Type}
/-- Calls of the second family read the function G. -/
def fixedAt (G : A → B) : (x : Z ⊕ A) → Prog Z V (Two V (fun _ => B) x) | .inl z => call z | .inr a => pure (G a)
variable [Fintype B] [Nonempty B] [Fintype (A → B)]
theorem mean_keeps (g : (z : Z) → τ → PMF (V z × τ)) (p : Prog (Z ⊕ A) (Two V fun _ => B) α) (U : A → Option B) (t : τ)
    (φ : α × τ → ℝ≥0∞) : mean (lawWith g (p.serve (keeps fun _ => unif B) U) t) (fun r => φ (r.1.1, r.2)) =
      mean (unif (A → B)) fun G => mean (lawWith g (p.via (fixedAt fun a => (U a).getD (G a))) t) φ := by
  induction p using Prog.induction_do generalizing U t with
  | hp a => simp only [serve_pure, via_pure, mean_lawWith_pure, mean_const]
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, mean_lawWith_sample_seq, ih]
    exact mean_comm _ _ _
  | hc x k ih =>
    simp only [serve_seq, serve_call, via_bind, via_call, mean_lawWith_seq, ih]
    rcases x with z | a
    · simp only [keeps, fixedAt, mean_lawWith_map, lawWith_call]
      exact mean_comm _ _ _
    · rcases e : U a with _ | v
      · rw [Steps.Ops.mean_update_unif a]
        simp only [keeps, fixedAt, e, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure, Option.getD_none, update_self]
        refine congrArg _ (funext fun v => congrArg _ (funext fun G => ?_))
        have : (fun x => (update U a (some v) x).getD (G x)) = fun x => (U x).getD (update G a v x) := funext fun x => by
          by_cases h : x = a
          · subst h; simp [e]
          · simp [h]
        rw [this]
      · simp only [keeps, fixedAt, e, mean_lawWith_pure, Option.getD_some]
theorem aside_same (p : Prog (Z ⊕ A) (Two V fun _ => B) α) :
    (aside (fun _ => unif B) p).Same (sample (unif (A → B)) >>= fun G => p.via (fixedAt G)) := fun _ g t => ext_mean fun φ => by
  rw [aside, mean_lawWith_map, mean_keeps, mean_lawWith_sample_seq]
  rfl
end Tables
end Stateless.Held
