import Moulin.Proof.Release
/-! # The long-term MAC key under repeated tests

The real test answers as the ideal one, but at one value of `χ` for each call. -/
noncomputable section
namespace Moulin.Cover
open Classical Common Finset Function Moulin.Proof
open scoped ENNReal
variable {ι : Type} (k : ι → F)

theorem same_answer (x : Shift ι) : ∃ χ₀, ∀ χ ≠ χ₀,
    (∀ j, loadError k χ x.1 x.2.1 x.2.2 j = 0) = (x.1 = 0 ∧ ∀ j, x.2.1 * k j = x.2.2 j) := by
  by_cases ha : x.1 = 0
  · refine ⟨0, fun χ _ => propext ?_⟩
    simp only [loadError, ha, Pi.zero_apply, add_zero, true_and]
    exact forall_congr' fun j => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  · by_cases h : ∃ χ, ∀ j, loadError k χ x.1 x.2.1 x.2.2 j = 0
    · obtain ⟨χ₀, h0⟩ := h
      exact ⟨χ₀, fun χ hχ => propext ⟨fun h => absurd ((loading ι k).2.1 _ _ _ ha χ χ₀ h h0) hχ, fun h => absurd h.1 ha⟩⟩
    · exact ⟨0, fun χ _ => propext ⟨fun h' => absurd ⟨χ, h'⟩ h, fun h => absurd h.1 ha⟩⟩

theorem Close.mono {ε ε' a b : ℝ≥0∞} (c : Close ε a b) (h : ε ≤ ε') : Close ε' a b :=
  ⟨c.1.trans (add_le_add_right h _), c.2.trans (add_le_add_right h _)⟩

def realTest (x : Shift ι) (χ : F) : PMF (Prop × F) := .pure (∀ j, loadError k χ x.1 x.2.1 x.2.2 j = 0, χ)
def idealTest (x : Shift ι) (_ : Unit) : PMF (Prop × Unit) := .pure (x.1 = 0 ∧ ∀ j, x.2.1 * k j = x.2.2 j, ())

theorem reload_close (A : Prog (Shift ι) (fun _ => Prop) Prop) (n : ℕ) (hA : A.Calls (fun _ => true) n) :
    Close (n * eps) (mean (unif F) fun χ => win (realTest k) A χ) (win (idealTest k) A ()) := by
  induction A generalizing n with
  | ret a => exact .rfl' (by simp only [win_ret, mean_const])
  | draw p f ih => simp only [win_draw]; rw [mean_comm]; exact .mean p fun b => ih b n (hA b)
  | ask x f ih =>
    obtain ⟨χ₀, h0⟩ := same_answer k x
    obtain ⟨h1, h2⟩ := hA
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h1; omega⟩
    have c := ih (x.1 = 0 ∧ ∀ j, x.2.1 * k j = x.2.2 j) n (h2 _)
    have e0 : mean (unif F) (fun χ => if χ = χ₀ then 1 else 0) = eps := by rw [mean_point, PMF.uniformOfFintype_apply, eps]
    have d : Close eps (mean (unif F) fun χ => win (realTest k) (f (∀ j, loadError k χ x.1 x.2.1 x.2.2 j = 0)) χ)
        (mean (unif F) fun χ => win (realTest k) (f (x.1 = 0 ∧ ∀ j, x.2.1 * k j = x.2.2 j)) χ) := by
      rw [← e0]
      constructor <;> rw [← mean_add] <;> refine mean_mono _ fun χ => ?_ <;> by_cases h : χ = χ₀
      · rw [if_pos h]; exact (win_le_one _ _ _).trans le_add_self
      · rw [h0 χ h]; exact le_self_add
      · rw [if_pos h]; exact (win_le_one _ _ _).trans le_add_self
      · rw [h0 χ h]; exact le_self_add
    have := d.trans c
    rw [show eps + n * eps = (n + 1 : ℕ) * eps by push_cast; ring] at this
    simpa only [win_ask, realTest, idealTest, mean_pure] using this

theorem reloading : Reloading := fun ι k n A hA => by
  have e1 : (loadings k).Pr A = (mean (unif F) fun χ => win (realTest k) A χ).toReal := by
    rw [Env.Pr, Env.law, bind_apply_eq]; rfl
  have e2 : (idealLoadings k).Pr A = (win (idealTest k) A ()).toReal := by
    rw [Env.Pr, Env.law]; exact congrArg (fun p : PMF Prop => (p True).toReal) (PMF.pure_bind _ _)
  rw [e1, e2]
  refine ((reload_close k A n hA).real (mean_le_one _ fun _ => win_le_one _ _ _) (win_le_one _ _ _)
    (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)))).trans_eq ?_
  rw [eps, fieldSize, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow,
    div_eq_mul_inv]
end Moulin.Cover
