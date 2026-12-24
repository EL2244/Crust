import Aggregate.Outer.Proof.Quantum.Defs
import Aggregate.Outer.Proof.Quantum.Turn
import Quantum.Proof.Compressed.LiftSchur
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W]

theorem _root_.Compressed.Bil.of_forall {Ed : DB C V → C → V → Prop} {g : ℝ} (h : ∀ ε > 0, Bil Ed √(g + ε)) :
    Bil Ed √g := by
  intro x y hx hy
  have hc : Continuous fun ε : ℝ => √(g + ε) * √(∑ E, ∑ j, x E j ^ 2) * √(∑ D, y D ^ 2) := by
    fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => h ε hε x y hx hy)

theorem rate_of_levels [Nonempty V] {PP : DB C V → Prop} {ht : DB C V → ℝ} {Rc : DB C V} {s : ℕ}
    {a e gLo gHi r : ℝ} (h : Levels PP ht Rc s a e gLo gHi r) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hLo : 0 ≤ gLo) (hHi : 0 ≤ gHi) (hr : 0 ≤ r) :
    Rate (omOf PP ht (1 + a + e)) Rc s ((1 + a + e + e) * gLo + a * gHi)
      ((1 + a + e + e + a) * r) := by
  intro T φ hT hφ
  set Φ := ∑ D, omOf PP ht (1 + a + e) D * ‖φ D‖ ^ 2 with hΦ
  let lam : DB C V → ℝ := fun D => 2 * (conj (φ D) * gen T φ D).re
  have lev : ∀ t ∈ Set.Icc 0 (a + e), ∀ g, 0 ≤ g → Bil (Cre (fun D => PP D ∧ t ≤ ht D) Rc s) g →
      |∑ D, (if PP D ∧ t ≤ ht D then 1 else 0) * lam D| ≤
        2 * √Φ * (g * √(bot T φ) + r * T.card * √(∑ D, ‖φ D‖ ^ 2)) := by
    intro t ht' g hg hb
    have := form_level _ Rc s g r hr hb (h.rem t ht') T φ hT hφ
    rw [← sum_gen_eq_form] at this
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · congr 1
      exact sum_congr rfl fun D _ => by simp only [lam]; congr
    · gcongr
      refine sum_le_sum fun D _ => ?_
      unfold omOf
      by_cases hP : PP D
      · have := (h.top D hP).2
        have := sq_nonneg ‖φ D‖
        simp only [hP, if_true]
        split_ifs <;> nlinarith
      · simp [hP]
  have c0 := lev 0 ⟨le_rfl, by linarith⟩ gLo hLo (h.lo 0 ⟨le_rfl, he⟩)
  have c1 := layer_cake lam (fun D => if PP D then min (ht D) e else 0) e _ he
    (fun D => by
      split_ifs with hP
      · exact ⟨le_min (h.top D hP).1 he, min_le_right _ _⟩
      · exact ⟨le_rfl, he⟩)
    (fun t ht' => by
      refine le_trans (le_of_eq ?_)
        (lev t ⟨ht'.1.le, by linarith [ht'.2]⟩ gLo hLo (h.lo t ⟨ht'.1.le, ht'.2⟩))
      congr 1
      refine sum_congr rfl fun D _ => ?_
      by_cases hP : PP D
      · simp [hP, ht'.2]
      · simp [hP, not_le.mpr ht'.1])
  have c2 := layer_cake lam (fun D => if PP D then max (ht D - e) 0 else 0) a _ ha
    (fun D => by
      split_ifs with hP
      · exact ⟨le_max_right _ _, max_le (by linarith [(h.top D hP).2]) ha⟩
      · exact ⟨le_rfl, ha⟩)
    (fun t ht' => by
      refine le_trans (le_of_eq ?_) (lev (t + e) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ gHi hHi
        (h.hi (t + e) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩))
      congr 1
      refine sum_congr rfl fun D _ => ?_
      by_cases hP : PP D
      · simp [hP, not_le.mpr ht'.1, le_sub_iff_add_le]
      · simp [hP, not_le.mpr ht'.1])
  have hsplit : form (omOf PP ht (1 + a + e)) T φ =
      (1 + a + e) * ∑ D, (if PP D ∧ 0 ≤ ht D then 1 else 0) * lam D -
        ∑ D, (if PP D then min (ht D) e else 0) * lam D -
        ∑ D, (if PP D then max (ht D - e) 0 else 0) * lam D := by
    rw [← sum_gen_eq_form, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun D _ => ?_
    unfold omOf
    by_cases hP : PP D
    · have : min (ht D) e + max (ht D - e) 0 = ht D := by
        rcases le_total (ht D) e with h1 | h1
        · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
      simp only [hP, (h.top D hP).1, and_self, if_true, lam]
      linear_combination (2 * (conj (φ D) * gen T φ D).re) * this
    · simp [hP]
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + a + e)]
  have := mul_le_mul_of_nonneg_left c0 (by linarith : 0 ≤ 1 + a + e)
  linarith

end Aggregate.Iop.Oracle.Flow
