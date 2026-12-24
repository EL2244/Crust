import Rime.Proof.Lemmas.Gaussian.RsdEnCtl
import Rime.Proof.Lemmas.Hybrids.CCap

open Finset Matrix

set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)
open Common.Smoothing (nega rmul)
open Rime.Lemmas.Hybrids.C (Q cR conj shr corr_all rho0 sum_sq_ball floor_shr sum_sq_floor abs_le_of_floor capGetD_ofFn)

theorem thm3W (g : Fin 256 → ℝ) {W : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball W) :
    Q g (cR c) ≤ W * g 0 + √(EnZ c : ℝ) * √(∑ m ∈ univ.erase 0, g m ^ 2) := by
  have e := Finset.add_sum_erase (s := (univ : Finset (Fin 256))) (a := (0 : Fin 256))
    (f := fun m => rmul (cR c) (conj (cR c)) m * g m) (Finset.mem_univ _)
  rw [corr_all, ← e, rho0, sum_sq_ball hc, ← energy_eq]
  refine add_le_add le_rfl ?_
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

noncomputable def uR (inv : ℤ) (g : Array ℤ) : Fin 256 → ℝ := fun m =>
  let u := fun j : ℕ => (g.getD j 0 : ℝ) * inv / 2 ^ 88
  if m.1 = 0 then u 0 else if m.1 ≤ 127 then u m.1 else if 129 ≤ m.1 then -u (256 - m.1) else 0
def UZ (inv : ℤ) (g : Array ℤ) (j : ℕ) : ℤ := shr (g.getD j 0 * inv) 48
def meanZ (W : ℕ) (inv : ℤ) (g : Array ℤ) : ℤ := shr (W * UZ inv g 0) 10 + 1
def offZ (inv : ℤ) (g : Array ℤ) : ℤ := ∑ j ∈ (univ : Finset (Fin 128)).erase 0, UZ inv g j ^ 2

lemma sum_uR_sq (inv : ℤ) (g : Array ℤ) :
    ∑ m ∈ univ.erase (0 : Fin 256), uR inv g m ^ 2 =
      2 * ∑ j ∈ Ico 1 128, ((g.getD j 0 : ℝ) * inv / 2 ^ 88) ^ 2 := by
  set u : ℕ → ℝ := fun j => (g.getD j 0 : ℝ) * inv / 2 ^ 88
  set F : ℕ → ℝ := fun m => if m = 0 then 0 else if m ≤ 127 then u m ^ 2
        else if 129 ≤ m then u (256 - m) ^ 2 else 0 with hF
  have h1 : ∑ m ∈ univ.erase (0 : Fin 256), uR inv g m ^ 2 = ∑ m ∈ range 256, F m := by
    rw [← Fin.sum_univ_eq_sum_range F 256, ← Finset.sum_erase_add _ _ (mem_univ (0 : Fin 256))]
    have hF0 : F ((0 : Fin 256) : ℕ) = 0 := by simp only [hF, Fin.val_zero, if_true]
    rw [hF0, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m.1 ≠ 0 := fun h => (mem_erase.1 hm).1 (Fin.ext h)
    simp only [uR, hm0, if_false, hF]
    split_ifs <;> (try (exfalso; omega)) <;> first | rfl | (rw [neg_sq]) | norm_num
  rw [h1]
  have h2 : ∀ m ∈ range 256, F m =
      (if 1 ≤ m ∧ m ≤ 127 then u m ^ 2 else 0) + (if 129 ≤ m ∧ m ≤ 255 then u (256 - m) ^ 2 else 0) := by
    intro m hm
    have := mem_range.1 hm
    simp only [hF]
    split_ifs <;> (try (exfalso; omega)) <;> (try simp)
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  have h3 : ∑ x ∈ (range 256).filter (fun m => 1 ≤ m ∧ m ≤ 127), u x ^ 2 = ∑ j ∈ Ico 1 128, u j ^ 2 := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
  have h4 : ∑ x ∈ (range 256).filter (fun m => 129 ≤ m ∧ m ≤ 255), u (256 - x) ^ 2 =
      ∑ j ∈ Ico 1 128, u j ^ 2 := by
    refine Finset.sum_nbij' (fun m => 256 - m) (fun j => 256 - j) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_filter, mem_range, mem_Ico] at hm ⊢; omega
    · intro j hj; simp only [mem_filter, mem_range, mem_Ico] at hj ⊢; omega
    · intro m hm; simp only [mem_filter, mem_range] at hm; omega
    · intro j hj; simp only [mem_Ico] at hj; omega
    · intro m _; rfl
  rw [h3, h4]; ring

set_option maxHeartbeats 1000000 in
theorem capCore (W : ℕ) (E R inv : ℤ) (g : Array ℤ) (hE : 0 < E) (hR : 0 ≤ R)
    (htest : shr (2 * E * offZ inv g) 20 < R * R) (c : Fin 256 → ℤ) (hc : c ∈ ball W) :
    Q (uR inv g) (cR c) ≤ meanZ W inv g / 2 ^ 30 + W / 2 ^ 40 +
      √((EnZ c : ℝ) / E) * ((R + 1) / 2 ^ 30 + √(254 * (E : ℝ)) / 2 ^ 40) := by
  set U : ℕ → ℤ := UZ inv g with hU
  set u : ℕ → ℝ := fun j => (g.getD j 0 : ℝ) * inv / 2 ^ 88 with hu
  have hclose : ∀ j, (U j : ℝ) ≤ u j * 2 ^ 40 ∧ u j * 2 ^ 40 < U j + 1 := by
    intro j
    have := floor_shr (g.getD j 0 * inv) 48
    have e : u j * 2 ^ 40 = ((g.getD j 0 * inv : ℤ) : ℝ) / 2 ^ 48 := by
      simp only [hu]; push_cast; field_simp
    rw [e]; exact this
  refine (thm3W _ hc).trans ?_
  have hu0 : uR inv g 0 = u 0 := by simp [uR, hu]
  rw [hu0, sum_uR_sq]
  have hmean : (W : ℝ) * u 0 ≤ meanZ W inv g / 2 ^ 30 + W / 2 ^ 40 := by
    have h0 := (hclose 0).2
    have := floor_shr (W * U 0) 10
    have hm : ((meanZ W inv g : ℤ) : ℝ) = (shr (W * U 0) 10 : ℝ) + 1 := by simp [meanZ, hU]
    push_cast at this
    have h1 : (W : ℝ) * (U 0 : ℝ) / 2 ^ 10 < meanZ W inv g := by rw [hm]; exact this.2
    have h40 : (2 : ℝ) ^ 40 = 2 ^ 10 * 2 ^ 30 := by norm_num
    rw [h40] at h0 ⊢
    rw [div_lt_iff₀ (by positivity)] at h1
    have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    have : (W : ℝ) * u 0 * (2 ^ 10 * 2 ^ 30) ≤ W * (U 0 + 1) := by nlinarith
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  have hoffR : ((offZ inv g : ℤ) : ℝ) = ∑ j ∈ Ico 1 128, (U j : ℝ) ^ 2 := by
    simp only [offZ]; push_cast
    refine Finset.sum_nbij' (fun j => j.1) (fun j => if h : j < 128 then ⟨j, h⟩ else 0) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_erase, mem_univ, and_true, mem_Ico] at hj ⊢
      have := j.2; have : j.1 ≠ 0 := fun h => hj (Fin.ext h); omega
    · intro j hj; simp only [mem_Ico] at hj; simp only [mem_erase, mem_univ, and_true]
      rw [dif_pos (by omega)]; intro h; have := congrArg Fin.val h; simp at this; omega
    · intro j _; simp [j.2]
    · intro j hj; simp only [mem_Ico] at hj; simp [show j < 128 by omega]
    · intro j _; rfl
  have hA : ∑ j ∈ Ico 1 128, u j ^ 2 ≤ ((√((offZ inv g : ℤ) : ℝ) + √127) / 2 ^ 40) ^ 2 := by
    rw [hoffR]
    refine sum_sq_floor U u fun j _ => ?_
    obtain ⟨h1, h2⟩ := hclose j
    exact abs_le_of_floor h1 h2
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hfilt : √(2 * E * offZ inv g : ℝ) < (R + 1) * 2 ^ 10 := by
    have h0 := (floor_shr (2 * E * offZ inv g) 20).2
    have h2 : ((shr (2 * E * offZ inv g) 20 : ℤ) : ℝ) + 1 ≤ (R : ℝ) * R := by exact_mod_cast htest
    have h3 : ((2 * E * offZ inv g : ℤ) : ℝ) < ((R : ℝ) + 1) ^ 2 * 2 ^ 20 := by
      rw [div_lt_iff₀ (by positivity)] at h0
      nlinarith
    push_cast at h3
    have hpos : (0 : ℝ) < (R + 1) * 2 ^ 10 := mul_pos (by linarith) (by norm_num)
    rw [Real.sqrt_lt' hpos]
    nlinarith
  have hoff0 : (0 : ℝ) ≤ (offZ inv g : ℤ) := by rw [hoffR]; positivity
  have hA2 : √(2 * ∑ j ∈ Ico 1 128, u j ^ 2) ≤ √2 * (√((offZ inv g : ℤ) : ℝ) + √127) / 2 ^ 40 := by
    rw [Real.sqrt_mul (by norm_num), mul_div_assoc]
    gcongr
    rw [show (√((offZ inv g : ℤ) : ℝ) + √127) / 2 ^ 40 = √(((√((offZ inv g : ℤ) : ℝ) + √127) / 2 ^ 40) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hA
  have hEn0 : (0 : ℝ) ≤ (EnZ c : ℤ) := by exact_mod_cast (Finset.sum_nonneg fun _ _ => sq_nonneg _ : (0 : ℤ) ≤ EnZ c)
  have hsplitE : √((EnZ c : ℤ) : ℝ) = √(((EnZ c : ℤ) : ℝ) / E) * √(E : ℝ) := by
    rw [← Real.sqrt_mul (div_nonneg hEn0 hER.le), div_mul_cancel₀ _ hER.ne']
  have hX : √((EnZ c : ℤ) : ℝ) * √(2 * ∑ j ∈ Ico 1 128, u j ^ 2) ≤
      √(((EnZ c : ℤ) : ℝ) / E) * ((√(2 * E * offZ inv g : ℝ) + √(254 * (E : ℝ))) / 2 ^ 40) := by
    rw [hsplitE, mul_assoc]
    gcongr
    calc √(E : ℝ) * √(2 * ∑ j ∈ Ico 1 128, u j ^ 2) ≤ √(E : ℝ) * (√2 * (√((offZ inv g : ℤ) : ℝ) + √127) / 2 ^ 40) :=
          mul_le_mul_of_nonneg_left hA2 (Real.sqrt_nonneg _)
      _ = (√(2 * E * offZ inv g : ℝ) + √(254 * (E : ℝ))) / 2 ^ 40 := by
          have e1 : √(2 * E * offZ inv g : ℝ) = √(E : ℝ) * √2 * √((offZ inv g : ℤ) : ℝ) := by
            rw [← Real.sqrt_mul hER.le, ← Real.sqrt_mul (by positivity)]; ring_nf
          have e2 : √(254 * (E : ℝ)) = √(E : ℝ) * √2 * √127 := by
            rw [← Real.sqrt_mul hER.le, ← Real.sqrt_mul (by positivity)]; ring_nf
          rw [e1, e2]; ring
  have hfin : (√(2 * E * offZ inv g : ℝ) + √(254 * (E : ℝ))) / 2 ^ 40 ≤ ((R : ℝ) + 1) / 2 ^ 30 + √(254 * (E : ℝ)) / 2 ^ 40 := by
    have h40 : (2 : ℝ) ^ 40 = 2 ^ 10 * 2 ^ 30 := by norm_num
    have : √(2 * E * offZ inv g : ℝ) / 2 ^ 40 ≤ ((R : ℝ) + 1) / 2 ^ 30 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), h40]; nlinarith
    rw [add_div]; linarith
  have hmono : √(((EnZ c : ℤ) : ℝ) / E) * ((√(2 * E * offZ inv g : ℝ) + √(254 * (E : ℝ))) / 2 ^ 40) ≤
      √(((EnZ c : ℤ) : ℝ) / E) * (((R : ℝ) + 1) / 2 ^ 30 + √(254 * (E : ℝ)) / 2 ^ 40) :=
    mul_le_mul_of_nonneg_left hfin (Real.sqrt_nonneg _)
  have e : ∑ j ∈ Ico 1 128, ((g.getD j 0 : ℝ) * inv / 2 ^ 88) ^ 2 = ∑ j ∈ Ico 1 128, u j ^ 2 := rfl
  rw [e]
  linarith [hmean, hX, hmono]

end Rime.Lemmas.Energy
