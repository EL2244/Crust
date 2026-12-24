import Ml87.Common.Dist
-- A copy of `Shared.Games.Base.MeanRime`, cut to what is used here, with no constant changed.
open Common

noncomputable section
namespace Shared.GamesRime
open Classical Finset Function
open scoped ENNReal

variable {α β γ : Type}

instance {Q : Type} {R : Q → Type} : LawfulMonad (Prog Q R) := by
  refine LawfulMonad.mk' (Prog Q R) ?_ ?_ ?_
  · intro α x
    induction x with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  · intro α β a f; rfl
  · intro α β γ x f g
    induction x with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)

theorem given_pos {p : PMF α} {test : α → Prop} {e : ℝ} (h : p.toOuterMeasure {x | ¬ test x} ≤ .ofReal e)
    (he : e < 1) : ∃ x ∈ {x | test x}, x ∈ p.support := by
  by_contra hn
  push Not at hn
  have h1 : p.toOuterMeasure {x | ¬ test x} = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro x hx ht; exact hn x ht hx
  rw [h1] at h
  have : (1 : ℝ≥0∞) < ENNReal.ofReal 1 := lt_of_le_of_lt h (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨he, one_pos⟩)
  simp at this
theorem given_support {p : PMF α} {test : α → Prop} {e : ℝ} (h : p.toOuterMeasure {x | ¬ test x} ≤ .ofReal e)
    (he : e < 1) : ∀ x ∈ (given p test).support, test x := by
  intro x hx
  unfold given at hx
  rw [dif_pos (given_pos h he)] at hx
  exact ((PMF.mem_support_filter_iff _).1 hx).1
theorem given_le {p : PMF α} {test : α → Prop} {e : ℝ} (h : p.toOuterMeasure {x | ¬ test x} ≤ .ofReal e)
    (h0 : 0 ≤ e) (he : e < 1) (x : α) : given p test x ≤ .ofReal (1 / (1 - e)) * p x := by
  unfold given
  rw [dif_pos (given_pos h he), PMF.filter_apply]
  set s := {x | test x}
  have hZ : ∑' a, s.indicator p a + ∑' a, sᶜ.indicator p a = 1 := by
    rw [← ENNReal.tsum_add]
    have : ∀ a, s.indicator p a + sᶜ.indicator p a = p a := fun a => Set.indicator_self_add_compl_apply s p a
    simp only [this]; exact PMF.tsum_coe p
  have hc : ∑' a, sᶜ.indicator p a ≤ .ofReal e := by
    rw [← PMF.toOuterMeasure_apply]; exact le_trans (le_of_eq (by congr 1)) h
  have hZ1 : ENNReal.ofReal (1 - e) ≤ ∑' a, s.indicator p a := by
    have h1 : (1 : ℝ≥0∞) ≤ ∑' a, s.indicator p a + .ofReal e := by rw [← hZ]; gcongr
    rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
    exact tsub_le_iff_right.2 h1
  have hpos : 0 < 1 - e := by linarith
  calc s.indicator p x * (∑' a, s.indicator p a)⁻¹ ≤ p x * (ENNReal.ofReal (1 - e))⁻¹ := by
        gcongr
        · exact Set.indicator_le_self _ _ _
    _ = .ofReal (1 / (1 - e)) * p x := by
        rw [mul_comm, one_div, ENNReal.ofReal_inv_of_pos hpos]

end Shared.GamesRime
