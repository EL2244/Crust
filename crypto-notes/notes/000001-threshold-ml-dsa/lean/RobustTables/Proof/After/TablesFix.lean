import RobustTables.Proof.After.Plan
import Common.KeyOnly.Proof.Whole
import Common.KeyOnly.Proof.Fixed
import MoulinCores.Proof.Wire.Relay.Sem
import MoulinCores.Proof.Wire.Pads.Cells

/-! # A private table may be fixed -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
open MeasureTheory
open MoulinCores (Blur)
open MoulinCores.Wire.Relay (both mean_aside)
variable {Q Q' Z σ σ' α β : Type} {A : Q → Type} {A' : Q' → Type} {V : Z → Type}

/-- A bound on means that holds under each fixed function holds under a random one. -/
theorem lazy_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (c : Prog Z V α) (c' : Prog Z V β) (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞)
    (h : ∀ g, mean (fixed g c) φ ≤ mean (fixed g c') φ') : mean (lazy ν c fun _ => none) φ ≤ mean (lazy ν c' fun _ => none) φ' := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  rw [← avg_eq_mean, ← avg_eq_mean, lazy_eq_integral, lazy_eq_integral]
  exact lintegral_mono fun g => h _

/-- The answers of a host as draws. -/
def fold (G : (x : Q) → σ → PMF (A x × σ)) : (x : Q ⊕ Z) → σ → Prog Z V (Two A V x × σ)
  | .inl x, s => sample (G x s)
  | .inr z, s => (·, s) <$> call z
theorem fixed_fold (G : (x : Q) → σ → PMF (A x × σ)) (g : (z : Z) → V z) (c : Prog (Q ⊕ Z) (Two A V) α) (s : σ) :
    fixed g (c.serve (fold G) s) = lawWith (beside G g) c s := by
  induction c using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, fixed_bind, fixed_sample, lawWith_sample_seq, ih]
  | hc x k ih =>
    rw [serve_seq, serve_call, fixed_bind, lawWith_call_seq]
    simp only [ih]
    rcases x with x | z
    · rw [fold, fixed_sample]; rfl
    · rw [fold, fixed_map, fixed_call, PMF.pure_map]; rfl
theorem mean_fold (ν : (z : Z) → PMF (V z)) (G : (x : Q) → σ → PMF (A x × σ)) (c : Prog (Q ⊕ Z) (Two A V) α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith G (aside ν c) s) φ = mean (lazy ν (c.serve (fold G) s) fun _ => none) φ := by
  rw [mean_aside, Blur.lazy_ro, mean_map, mean_lawWith_serve]
  have e := lawWith_abs (h := both ν G) (h' := under (ro ν) (fold G)) Prod.swap (fun x u => by
    rcases x with x | z
    · simp only [both, under, fold, lawWith_sample, PMF.map_comp]; rfl
    · simp only [both, under, fold, lawWith_map, lawWith_call, PMF.map_comp]; rfl) c ((fun _ => none), s)
  refine Eq.trans ?_ (congrArg (mean · fun r => φ (r.1, r.2.1)) e)
  rw [mean_map]; rfl
/-- **A private table may be fixed** on both sides of a bound. -/
theorem aside_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (G : (x : Q) → σ → PMF (A x × σ)) (G' : (x : Q') → σ' → PMF (A' x × σ'))
    (c : Prog (Q ⊕ Z) (Two A V) α) (c' : Prog (Q' ⊕ Z) (Two A' V) β) (s : σ) (s' : σ') (φ : α × σ → ℝ≥0∞) (φ' : β × σ' → ℝ≥0∞)
    (h : ∀ g, mean (lawWith (beside G g) c s) φ ≤ mean (lawWith (beside G' g) c' s') φ') :
    mean (lawWith G (aside ν c) s) φ ≤ mean (lawWith G' (aside ν c') s') φ' := by
  rw [mean_fold, mean_fold]
  exact lazy_le ν _ _ _ _ fun g => by rw [fixed_fold, fixed_fold]; exact h g
/-- Reads that are ignored, under a host with no state. -/
theorem blur_via {ν : (z : Z) → PMF (V z)} {k k' : (x : Q) → Prog Z V (A x)} (e : ∀ x, Blur ν (k x) (k' x)) (D : Prog Q A α) :
    Blur ν (D.via k) (D.via k') := by
  induction D with
  | ret a => exact .refl _
  | draw l f ih => exact Blur.right (sample l) ih
  | ask x f ih => exact Blur.bind (e x) ih

end RobustTables.After
