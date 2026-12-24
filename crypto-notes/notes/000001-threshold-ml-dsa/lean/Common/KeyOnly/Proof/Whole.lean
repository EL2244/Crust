import Common.OracleGames.Proof.Mean
/-! # Affine bounds pass from fixed functions to a random oracle -/
noncomputable section
namespace Common.KeyOnly.Whole
open Classical Function MeasureTheory
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

theorem avg_true (p : PMF Prop) : avg p (fun a => if a then 1 else 0) = p True := by
  unfold avg
  rw [tsum_eq_single True fun b hb => mul_eq_zero_of_right _ (if_neg fun h => hb (eq_true h))]; simp
/-- An affine bound that holds under each fixed function holds under a random oracle. -/
theorem lift [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p₁ p₂ p₃ : Prog Z V Prop) (c d : ℝ≥0∞)
    (h : ∀ g, fixed g p True ≤ c * (fixed g p₁ True + fixed g p₂ True + fixed g p₃ True) + d) :
    lazy ν p (fun _ => none) True ≤
      c * (lazy ν p₁ (fun _ => none) True + lazy ν p₂ (fun _ => none) True + lazy ν p₃ (fun _ => none) True) + d := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have m (p : Prog Z V Prop) : Measurable fun g => avg (fixed (cover (fun _ => none) g) p) fun a => if a then 1 else 0 :=
    (measurable_fixed p _).comp (measurable_cover _)
  simp only [← avg_true, lazy_eq_integral] at h ⊢
  rw [← lintegral_add_left (m p₁), ← lintegral_add_left ((m p₁).fun_add (m p₂)),
    ← lintegral_const_mul c (((m p₁).fun_add (m p₂)).fun_add (m p₃))]
  refine (lintegral_mono fun g => h _).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
end Common.KeyOnly.Whole
