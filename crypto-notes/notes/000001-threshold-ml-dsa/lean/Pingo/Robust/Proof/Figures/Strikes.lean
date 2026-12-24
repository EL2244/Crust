import Pingo.Robust.Statement.Figures
import Pingo.Bound.Proof.Numbers
import JointTest.Proof.CosetMoment
/-! # Robust Pingo: strikes in audits

The last of nine strikes in a window is itself an audit, with eight strikes among the 1,023 audits before it. -/
set_option exponentiation.threshold 700
noncomputable section
namespace Pingo.Robust.Proof
open Finset Common
open Glaze.Proof (bits_pos bits_lit)
open Pingo.Bound.Proof
open scoped ENNReal

namespace Figures
/-- Over independent draws, the chances of a test at the places of a set multiply. -/
lemma mean_all {ι β : Type} [Fintype ι] (ν : ι → PMF β) (S : Finset ι) (P : β → Prop) :
    mean (indep ν) (fun x => ind (∀ s ∈ S, P (x s))) = ∏ s ∈ S, mean (ν s) fun b => ind (P b) := by
  classical
  have e (x : ι → β) : ind (∀ s ∈ S, P (x s)) = ∏ s, ind (s ∈ S → P (x s)) := by
    by_cases h : ∀ s ∈ S, P (x s)
    · rw [ind_pos h, prod_eq_one fun s _ => ind_pos (h s)]
    · obtain ⟨s, hs⟩ := not_forall.1 h
      rw [ind_neg h, prod_eq_zero (mem_univ s) (ind_neg hs)]
  simp only [e]
  rw [JointTest.Proof.mean_indep_prod ν fun s b => ind (s ∈ S → P b), ← prod_mul_prod_compl S, prod_eq_one (s := Sᶜ), mul_one]
  · exact prod_congr rfl fun s hs => by simp only [hs, forall_const]
  · exact fun s hs => by simp [mem_compl.1 hs, ind_pos]

variable {n : ℕ}
/-- The `w` audits before `t`. -/
def before (w : ℕ) (t : Fin n) : Finset (Fin n) := {s | s < t ∧ t.val ≤ s.val + w}

lemma card_before (w : ℕ) (t : Fin n) : #(before w t) ≤ w := by
  refine (card_le_card_of_injOn (t := range w) (fun s => t.val - 1 - s.val) (fun s hs => ?_) fun s hs s' hs' e => ?_).trans_eq (card_range w)
  · have := (mem_filter.1 hs).2
    simp only [coe_range, Set.mem_Iio, Fin.lt_def] at this ⊢
    omega
  · have := (mem_filter.1 hs).2.1; have := (mem_filter.1 hs').2.1
    simp only [Fin.lt_def, Fin.ext_iff] at *
    omega

lemma last_strike {k w : ℕ} {y : Fin n → Bool} {t : Fin n} (h : k + 1 ≤ #{s | s ≤ t ∧ t.val < s.val + (w + 1) ∧ y s}) :
    ∃ u, ∃ S ∈ powersetCard k (before w u), ∀ s ∈ insert u S, y s := by
  set A : Finset (Fin n) := {s | s ≤ t ∧ t.val < s.val + (w + 1) ∧ y s}
  have ne : A.Nonempty := card_pos.1 (by omega)
  have top := A.max'_mem ne
  obtain ⟨S, sub, hS⟩ := exists_subset_card_eq (s := A.erase (A.max' ne)) (n := k) (by rw [card_erase_of_mem top]; omega)
  refine ⟨A.max' ne, S, mem_powersetCard.2 ⟨fun s hs => ?_, hS⟩, fun s hs => ?_⟩
  · obtain ⟨a, b⟩ := mem_erase.1 (sub hs)
    have c := (mem_filter.1 b).2.2.1
    have d := Fin.le_def.1 (mem_filter.1 top).2.1
    exact mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (A.le_max' s b) a, by omega⟩
  · rcases mem_insert.1 hs with rfl | hs
    · exact (mem_filter.1 top).2.2.2
    · exact (mem_filter.1 (mem_of_mem_erase (sub hs))).2.2.2

/-- A failure, or `k + 1` strikes among `w + 1` audits in a row. -/
lemma strikes_le (k w : ℕ) (ν : Fin n → PMF (Bool × Bool)) {p r : ℝ≥0∞} (hp : ∀ t, (ν t).toOuterMeasure {x | x.1} ≤ p)
    (hr : ∀ t, (ν t).toOuterMeasure {x | x.2} ≤ r) :
    (indep ν).toOuterMeasure {x | ∃ t, (x t).2 ∨ k + 1 ≤ #{s | s ≤ t ∧ t.val < s.val + (w + 1) ∧ (x s).1}} ≤
      n * (r + w.choose k * p ^ (k + 1)) := by
  rw [← mean_ind]
  refine (mean_ind_mono (E' := fun x => ∃ t ∈ univ, (∀ s ∈ ({t} : Finset (Fin n)), (x s).2) ∨
    ∃ S ∈ powersetCard k (before w t), ∀ s ∈ insert t S, (x s).1) _ fun x _ h => ?_).trans ?_
  · obtain ⟨t, h | h⟩ := h
    · exact ⟨t, mem_univ _, .inl fun s hs => mem_singleton.1 hs ▸ h⟩
    · obtain ⟨u, hu⟩ := last_strike (y := fun s => (x s).1) h
      exact ⟨u, mem_univ _, .inr hu⟩
  refine (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (r + w.choose k * p ^ (k + 1)) fun t _ => ?_).trans_eq
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]))
  refine (mean_ind_or_le ..).trans (add_le_add ?_ ?_)
  · rw [mean_all ν {t} fun b => b.2, prod_singleton, mean_ind]; exact hr t
  refine (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (p ^ (k + 1)) fun S hS => ?_).trans ?_)
  · obtain ⟨sub, hS⟩ := mem_powersetCard.1 hS
    have out : t ∉ S := fun c => lt_irrefl t (mem_filter.1 (sub c)).2.1
    rw [mean_all ν _ fun b => b.1, ← hS, ← card_insert_of_notMem out]
    exact prod_le_pow_card _ _ _ fun s _ => (mean_ind ..).trans_le (hp s)
  · rw [card_powersetCard, nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.2 (Nat.choose_le_choose k (card_before w t))) _

lemma le_ofReal {α : Type} (p : PMF α) (E : α → Prop) {c : ℝ} (h : (p.toOuterMeasure {a | E a}).toReal ≤ c) :
    p.toOuterMeasure {a | E a} ≤ .ofReal c :=
  (ENNReal.ofReal_toReal (mean_ind p E ▸ mean_ind_ne_top p E)).symm.trans_le (ENNReal.ofReal_le_ofReal h)

lemma low_39_8 : 0.5743 / 2 ^ 39 ≤ bits 39.8 := bits_low 39 5 4 (by norm_num) (by norm_num) (by norm_num)
end Figures
open Figures

theorem strikes : Strikes := by
  intro n ν hp hr
  have p0 : 0 ≤ 1.01 * bits 12 := mul_nonneg (by norm_num) (bits_pos _).le
  have r0 : 0 ≤ 1.01 * bits 40 := mul_nonneg (by norm_num) (bits_pos _).le
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg n.cast_nonneg (bits_pos _).le)
    ((strikes_le 8 1023 ν (fun t => le_ofReal _ _ (hp t)) fun t => le_ofReal _ _ (hr t)).trans ?_)
  rw [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow p0, ← ENNReal.ofReal_natCast (Nat.choose ..),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add r0 (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_trans ?_ low_39_8)) _
  have c : ((1023 : ℕ).choose 8 : ℝ) ≤ ((1023 : ℕ) : ℝ) ^ 8 / ((8 : ℕ).factorial : ℝ) := Nat.choose_le_pow_div 8 1023
  refine (add_le_add_right (mul_le_mul_of_nonneg_right c (by positivity)) _).trans ?_
  simp only [bits, bits_num]
  norm_num [Nat.factorial]

end Pingo.Robust.Proof
