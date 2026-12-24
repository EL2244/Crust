import Flurry.Proof.UnreadBase
import Flurry.Proof.BaseFrame
import Common.Dist
import Common.Oracle
import Common.Tools.Mean
import Common.Prog
import Common.MLDSA
import Common.Basic
/-! # Open and Reveal as means at fixed oracles, up to the part of the code that draws -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Z σ α β : Type} {V : Z → Type} (g : (z : Z) → V z)

/-- The mean of F over the results of an act. -/
def amean (p : Act σ V α) (s : σ) (F : Option α × σ → ℝ≥0∞) : ℝ≥0∞ := mean (Common.fixed g (p.run s)) F
theorem over_bind (p : Act σ V α) (f : α → Act σ V β) (s : σ) (F : Option β × σ → ℝ≥0∞) :
    amean g (p >>= f) s F = amean g p s fun r => r.1.elim (F (none, r.2)) fun a => amean g (f a) r.2 F := by
  unfold amean
  rw [act_run_bind, fx_bind, mean_bind]
  congr 1; funext r
  rcases r with ⟨_ | a, s'⟩
  · exact mean_pure _ _
  · rfl
theorem over_need (o : Option α) (s : σ) (F : Option α × σ → ℝ≥0∞) : amean g (need o) s F = F (o, s) := mean_pure _ _
theorem over_pure (a : α) (s : σ) (F : Option α × σ → ℝ≥0∞) : amean g (pure a) s F = F (some a, s) := mean_pure _ _
theorem over_test (p : Prop) (f : Unit → Act σ V β) (s : σ) (F : Option β × σ → ℝ≥0∞) :
    amean g (test p >>= f) s F = if p then amean g (f ()) s F else F (none, s) := by
  rw [over_bind, test, over_need]; split_ifs <;> rfl
theorem over_sample (p : PMF α) (f : α → Act σ V β) (s : σ) (F : Option β × σ → ℝ≥0∞) :
    amean g (up (sample p) >>= f) s F = mean p fun a => amean g (f a) s F := by
  rw [over_bind, amean, up_run, fx_map, fx_sample, mean_map]; rfl
theorem over_modify (e : σ → σ) (a : α) (s : σ) (F : Option α × σ → ℝ≥0∞) :
    amean g (modify e >>= fun _ => pure a) s F = F (some a, e s) := by
  rw [over_bind, amean, modify_run, fx_pure, mean_pure]; exact over_pure ..
variable (c : Code G σ V) (rho : Rho) (A : Mat) (m : Mem G) (K : σ)
theorem mean_step (x : Call G) (F : x.Reply × Mem G × σ → ℝ≥0∞) : mean (atFixed g c rho A x (m, K)) F =
    amean g (inner c rho A m x) K fun r => F (r.1.map (·.1), r.1.elim (m.refused x) (·.2), r.2) := by
  rw [atFixed, step_run, fx_map, mean_map]; rfl
theorem mean_open (o : ℕ) (e : Opening G) (sum : Cover) (F : Option Seed × Mem G × σ → ℝ≥0∞) :
    mean (atFixed g c rho A (.open o e sum) (m, K)) F = (m.offers o).elim (F (none, m, K)) fun a =>
      if OpenOk m a e then amean g (c.callG (.key e)) K fun r => r.1.elim (F (none, m, r.2)) fun kid =>
        amean g (c.open m o (newKey e a sum kid)) r.2 fun r' =>
          F (r'.1, r'.1.elim m (fun _ => m.afterOpen o (newKey e a sum kid)), r'.2)
      else F (none, m, K) := by
  rw [mean_step, inner, over_bind, over_need]
  cases m.offers o with
  | none => rfl
  | some a =>
    simp only [Option.elim_some, over_test]
    split_ifs
    · rw [over_bind]; congr 1; funext r
      rcases r with ⟨_ | kid, s⟩
      · rfl
      · simp only [Option.elim_some]
        rw [over_bind]; congr 1; funext r'
        rcases r' with ⟨_ | sp, s'⟩
        · rfl
        · exact over_pure ..
    · rfl
theorem mean_reveal (κ τ salt S L sum msg) (F : Option Seed × Mem G × σ → ℝ≥0∞) :
    mean (atFixed g c rho A (.reveal κ τ salt S L sum msg) (m, K)) F = (m.keys κ).elim (F (none, m, K)) fun k =>
      k.done.elim (F (none, m, K)) fun d => (m.tokens τ).elim (F (none, m, K)) fun a =>
      if RevealOk κ k a S L then amean g (liftM (muOf c.callH d.1 msg)) K fun r => r.1.elim (F (none, m, r.2)) fun mu =>
        amean g (c.reveal m τ k a ⟨k.kid, mu, salt, S, L, sum⟩) r.2 fun r' =>
          F (r'.1, r'.1.elim m (fun _ => m.afterReveal κ τ k d.1 a msg ⟨k.kid, mu, salt, S, L, sum⟩), r'.2)
      else F (none, m, K) := by
  rw [mean_step, inner, over_bind, over_need]
  cases m.keys κ with
  | none => rfl
  | some k =>
    simp only [Option.elim_some]
    rw [over_bind, over_need]
    cases k.done with
    | none => rfl
    | some d =>
      simp only [Option.elim_some]
      rw [over_bind, over_need]
      cases m.tokens τ with
      | none => rfl
      | some a =>
        simp only [Option.elim_some, over_test]
        split_ifs
        · rw [over_bind]; congr 1; funext r
          rcases r with ⟨_ | mu, s⟩
          · rfl
          · simp only [Option.elim_some]
            rw [over_bind]; congr 1; funext r'
            rcases r' with ⟨_ | sp, s'⟩
            · rfl
            · exact over_pure ..
        · rfl
theorem over_guard_open (o : ℕ) (k : Key G) (F : Option Seed × σ → ℝ≥0∞) : amean g ((guard c).open m o k) K F =
    if ∀ e ∈ m.opened, e.2.1 = k.kid → e.2.2 = k.toOpening ∧ e.1 ≠ k.i then amean g (c.open m o k) K F else F (none, K) :=
  (over_test ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)
theorem over_guard_reveal (τ k a ct) (F : Option Seed × σ → ℝ≥0∞) : amean g ((guard c).reveal m τ k a ct) K F =
    if ¬ m.Bound ct k.i then amean g (c.reveal m τ k a ct) K F else F (none, K) :=
  (over_test ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)
/-- The last check reads a code only through its calls of H. -/
theorem ends_eq {c' : Code G σ V} (h : c.callH = c'.callH) (W) : ends g c A W rho = ends g c' A W rho := by
  unfold ends reading; rw [h]
/-- A call of a hash leaves the state as it is. -/
theorem hash_keeps (x : Call G) (hx : x.isHash = true) (s : Mem G × σ) :
    ∀ r ∈ (atFixed g c rho A x s).support, r.2 = s := by
  refine fx_leaves g (P := fun r : x.Reply × Mem G × σ => r.2 = s) ?_
  cases x <;> first | (simp [Call.isHash] at hx; done) | exact leaves_map' _ fun _ => rfl
end Flurry
