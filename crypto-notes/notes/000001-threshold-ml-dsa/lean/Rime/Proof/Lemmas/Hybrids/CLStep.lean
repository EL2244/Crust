import Rime.Proof.Lemmas.Hybrids.CLRing
import Rime.Proof.Lemmas.Hybrids.CMRing

open Finset Matrix

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball mem_ball)
set_option maxRecDepth 8000

def eOf (a : Array ℤ) : Array ℤ := Array.ofFn (n := 128) fun j => if j.1 = 0 then 0 else clampL (a.getD j 0)
def enOf (a : Array ℤ) : ℤ := square (eOf a) 0
def ctOf (cut : ℕ → ℤ) (k : ℕ) (a : Array ℤ) : ℤ := shr (2 * (Int.toNat (enOf a) / 255).sqrt * cut (k - 2)) 8
def uOf (cut : ℕ → ℤ) (k : ℕ) (a : Array ℤ) : ℤ :=
  (k - 1 : ℤ) * ctOf cut k a + 2 * ∑ j ∈ (univ : Finset (Fin 128)).erase 0, posZ (2 * |(eOf a).getD j 0| - ctOf cut k a)
def scOf (cut : ℕ → ℤ) (k : ℕ) (a : Array ℤ) : ℤ :=
  shr (2 * psiZ (min (uOf cut k a) (8 * ONE)) * ((2 : ℤ) ^ 40 / (256 - k + 1) + 1)) 40 + 1

theorem stepZ_eq (cut : ℕ → ℤ) (k : ℕ) (a : Array ℤ) : stepZ cut k a =
    (Array.ofFn (n := 128) (fun j => if j.1 = 0 then 0 else (eOf a).getD j 0 + shr (scOf cut k a * square (eOf a) j.1) 60),
      (k - 1 : ℤ) * (shr (scOf cut k a * enOf a) 60 + 1),
      ((List.range 127).all fun i => decide (|a.getD (i + 1) 0| ≤ LIMIT)) && decide (uOf cut k a ≤ 8 * ONE)) := rfl

lemma getD_ofFn (f : Fin 128 → ℤ) (j : ℕ) (hj : j < 128) : (Array.ofFn f).getD j 0 = f ⟨j, hj⟩ := by
  simp [Array.getD_eq_getD_getElem?, hj]

theorem toR_eOf {a : Array ℤ} (h : ((List.range 127).all fun i => decide (|a.getD (i + 1) 0| ≤ LIMIT)) = true)
    (s : ℝ) : toR s (eOf a) = toR s a := by
  have hr : ∀ j, 1 ≤ j → j ≤ 127 → (eOf a).getD j 0 = a.getD j 0 := by
    intro j h1 h2
    rw [eOf, getD_ofFn _ j (by omega)]
    simp only [Fin.val_mk, if_neg (show j ≠ 0 by omega)]
    have := List.all_eq_true.1 h (j - 1) (List.mem_range.2 (by omega))
    rw [show j - 1 + 1 = j by omega, decide_eq_true_eq] at this
    unfold clampL LIMIT at *
    rw [abs_le] at this
    rw [min_eq_left this.2, max_eq_right this.1]
  funext m
  unfold toR
  have hm := m.2
  split_ifs with h1 h2
  · rw [hr _ h1.1 h1.2]
  · rw [hr _ (by omega) (by omega)]
  · rfl

lemma sum_range_256 (F : ℕ → ℝ) (hF : ∀ j, 1 ≤ j → j ≤ 127 → F (256 - j) = F j) :
    ∑ i ∈ range 256, F i = F 0 + F 128 + 2 * ∑ j ∈ Ico 1 128, F j := by
  have e1 : ∑ i ∈ range 256, F i = ∑ i ∈ range 128, F i + ∑ i ∈ Ico 128 256, F i :=
    (Finset.sum_range_add_sum_Ico F (by norm_num)).symm
  have e2 : ∑ i ∈ range 128, F i = F 0 + ∑ i ∈ Ico 1 128, F i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num)]
  have e3 : ∑ i ∈ Ico 128 256, F i = F 128 + ∑ i ∈ Ico 129 256, F i :=
    Finset.sum_eq_sum_Ico_succ_bot (by norm_num) F
  have e4 : ∑ i ∈ Ico 129 256, F i = ∑ j ∈ Ico 1 128, F j := by
    have := Finset.sum_Ico_reflect F 1 (show 128 ≤ 256 + 1 by norm_num)
    simp only [show 256 + 1 - 128 = 129 by norm_num, show 256 + 1 - 1 = 256 by norm_num] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_Ico.1 hj; exact hF j this.1 (by omega)
  rw [e1, e2, e3, e4]; ring

lemma sum_erase0_sym (f : Fin 256 → ℝ) (hf : ∀ m : Fin 256, m ≠ 0 → f (-m) = f m) :
    ∑ m ∈ (univ : Finset (Fin 256)).erase 0, f m =
      f 128 + 2 * ∑ j ∈ (univ : Finset (Fin 128)).erase 0, f ⟨j.1, by omega⟩ := by
  set F : ℕ → ℝ := fun i => if h : i < 256 then f ⟨i, h⟩ else 0 with hFdef
  have hsum : ∑ m : Fin 256, f m = ∑ i ∈ range 256, F i := by
    rw [← Fin.sum_univ_eq_sum_range F 256]
    exact Finset.sum_congr rfl fun m _ => by simp [F, m.2]
  have hsym : ∀ j, 1 ≤ j → j ≤ 127 → F (256 - j) = F j := by
    intro j h1 h2
    simp only [F, dif_pos (show 256 - j < 256 by omega), dif_pos (show j < 256 by omega)]
    have := hf ⟨j, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega)
    rw [← this]; congr 1; ext; simp [Fin.val_neg']; omega
  have hA : ∑ x : Fin 128, f ⟨x.1, by omega⟩ = ∑ i ∈ range 128, F i := by
    rw [← Fin.sum_univ_eq_sum_range F 128]
    exact Finset.sum_congr rfl fun x _ => by simp [F, show x.1 < 256 by omega]
  have h128 : ∑ j ∈ (univ : Finset (Fin 128)).erase 0, f ⟨j.1, by omega⟩ = ∑ j ∈ Ico 1 128, F j := by
    rw [Finset.sum_erase_eq_sub (mem_univ _), hA, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by norm_num)]
    simp only [F, dif_pos (show (0 : ℕ) < 256 by norm_num)]
    have : (⟨0, by norm_num⟩ : Fin 256) = ⟨(0 : Fin 128).1, by omega⟩ := rfl
    rw [this]; ring
  rw [Finset.sum_erase_eq_sub (mem_univ _), hsum, sum_range_256 F hsym, h128]
  simp only [F, dif_pos (show (0 : ℕ) < 256 by norm_num), dif_pos (show (128 : ℕ) < 256 by norm_num)]
  have h0 : (⟨0, by norm_num⟩ : Fin 256) = 0 := rfl
  have h1 : (⟨128, by norm_num⟩ : Fin 256) = 128 := rfl
  rw [h0, h1]; ring

lemma ctOf_nonneg (cut : ℕ → ℤ) (k : ℕ) (a : Array ℤ) (hcut : 0 ≤ cut (k - 2)) : 0 ≤ ctOf cut k a := by
  unfold ctOf shr
  exact Int.ediv_nonneg (by positivity) (by positivity)

theorem hU_step (cut : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) (arr : Array ℤ) (hcut : 0 ≤ cut (k - 2))
    (c : Fin 256 → ℤ) (hc : c ∈ ball (k - 1)) (j : Fin 256) (hj : c j = 0) :
    |2 * (nega (toR (2 ^ 30) (eOf arr)) *ᵥ cR c) j| ≤ (uOf cut k arr : ℝ) / 2 ^ 30 := by
  set a := toR (2 ^ 30) (eOf arr) with ha
  set t : ℝ := (ctOf cut k arr : ℝ) / 2 ^ 30 with ht
  have ht0 : 0 ≤ t := by rw [ht]; have := ctOf_nonneg cut k arr hcut; positivity
  refine (udet a k c j t (toR_zero _ _) hc hj ht0).trans (le_of_eq ?_)
  have hsym : ∀ m : Fin 256, m ≠ 0 → max 0 (2 * |a (-m)| - t) = max 0 (2 * |a m| - t) := by
    intro m hm
    rw [(SA_iff a).1 (SA_toR _ _) m hm, abs_neg]
  rw [sum_erase0_sym (fun m => max 0 (2 * |a m| - t)) hsym]
  have h128 : a 128 = 0 := by
    rw [ha]; unfold toR; simp
  have hj' : ∀ x : Fin 128, x ∈ (univ : Finset (Fin 128)).erase 0 →
      max 0 (2 * |a ⟨x.1, by omega⟩| - t) = (posZ (2 * |(eOf arr).getD x 0| - ctOf cut k arr) : ℝ) / 2 ^ 30 := by
    intro x hx
    have hx0 : x.1 ≠ 0 := fun h => (Finset.mem_erase.1 hx).1 (Fin.ext h)
    have hx1 := x.2
    have hav : a ⟨x.1, by omega⟩ = ((eOf arr).getD x 0 : ℝ) / 2 ^ 30 := by
      rw [ha]; unfold toR; rw [if_pos (by simp; omega)]
    rw [hav, ht, posZ]
    push_cast
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
    rw [show 2 * (|((eOf arr).getD x 0 : ℝ)| / 2 ^ 30) - (ctOf cut k arr : ℝ) / 2 ^ 30
        = (2 * |((eOf arr).getD x 0 : ℝ)| - ctOf cut k arr) / 2 ^ 30 by ring]
    rw [max_comm, ← max_div_div_right (by positivity : (0 : ℝ) ≤ 2 ^ 30), zero_div]
  rw [Finset.sum_congr rfl hj', h128, abs_zero, mul_zero, zero_sub, max_eq_left (by linarith), zero_add,
    ← Finset.sum_div, uOf]
  push_cast
  rw [Nat.cast_sub hk, ht]
  push_cast
  ring

end Rime.Lemmas.Hybrids.C
