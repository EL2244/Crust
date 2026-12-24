import Graupel.Keygen.Whole.Witness.SizesRateDraws
import Graupel.Keygen.Whole.Proof.Laws.Regroup
import Graupel.Keygen.Whole.Statement.Game
/-! # Key generation: the opened values and the projections of each uploader fit their widths -/
noncomputable section
namespace Graupel.Keygen.Whole.Rate
open Classical Finset Real Common Common.Subgaussian
open Checks (Bits)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep
variable {x : Place → ℤ} {U : Finset Party} {T : ℕ}

theorem abs_le_of_sum {ι κ : Type} [Fintype ι] [Fintype κ] {v : ι → κ → ℤ} {B : ℤ} (hB : 0 ≤ B)
    (h : ∑ i, ∑ k, v i k ^ 2 ≤ B ^ 2) (i : ι) (k : κ) : |v i k| ≤ B :=
  abs_le.2 (abs_le_of_sq_le_sq' (((single_le_sum (f := fun k => v i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans
    (single_le_sum (f := fun i => ∑ k, v i k ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))).trans h) hB)
theorem value_le (hx : Bounded x) : ∀ p, |x p| ≤ 2201322
  | .sk a k => (hx.sk a k).trans (by norm_num)
  | .square a k => (abs_le_of_sum (by norm_num) hx.square a k).trans (by norm_num)
  | .ok k => (hx.ok k).trans (by norm_num)
  | .lock j n => (hx.lock j n).trans (by norm_num)
  | .product j k => (abs_le_of_sum (by norm_num) hx.product j k).trans (by norm_num)
  | .s1 i => (hx.s1 i).trans (by norm_num)
  | .s2 i => (hx.s2 i).trans (by norm_num)
  | .auto k => by
    have := Moved.auto_parts hx
    by_cases h : k = 0
    · rw [h]; have := abs_le.1 this.1; rw [abs_le]; omega
    · exact (single_le_sum (f := fun k => |x (.auto k)|) (fun _ _ => abs_nonneg _) (mem_filter.2 ⟨mem_univ k, h⟩)).trans this.2

theorem opened_rare (hT : T ≤ 128) (hU : #U ≤ T) (hx : Bounded x) (o : Bool) :
    mean draws (fun f => ind (¬ ∀ p, 2 * |opened x U (cover o ∘ f) p| < Checks.P')) ≤ .ofReal (1 / 1000) := by
  have t : (T : ℝ) ≤ 128 := by exact_mod_cast hT
  have tail (p : Place) := abs_tail (proxy1_draws hU (proxy_at proxy_mask p) (sq_nonneg _)) (B := 8 * 10 ^ 12) (by norm_num)
    (by rw [Widths.wide_sq]; linarith)
  refine le_trans (mean_ind_mono _ fun f _ hf => ?_)
    ((union_le Widths.card_place.le tail).trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  by_contra c
  refine hf fun p => ?_
  have a : |∑ i ∈ U, (f i).mask p| ≤ 8 * 10 ^ 12 := by exact_mod_cast not_lt.1 fun h => c ⟨p, h⟩
  have b := value_le hx p
  have := abs_sub (x p) (∑ i ∈ U, (f i).mask p)
  rw [opened, Checks.P']
  cases o
  · rw [sum_eq_zero (f := fun i => ((cover false ∘ f) i).mask p) fun _ _ => rfl, sub_zero]; omega
  · show 2 * |x p - ∑ i ∈ U, (f i).mask p| < _; omega

theorem entry_eq (bits : Bits) (r : Fin 512) (j : Fin 61440) : Projection.ternary (bits r j) = entry bits r j := by
  rw [entry, show Fin.ofNat 61440 j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
theorem entry_abs (bits : Bits) (r : Fin 512) (j : ℕ) : |entry bits r j| ≤ 1 := by
  unfold entry; generalize bits r _ = b; revert b; decide
theorem entry_sq (bits : Bits) (r : Fin 512) (n : ℕ) : ∑ j : Fin n, (entry bits r j : ℝ) ^ 2 ≤ n :=
  (sum_le_card_nsmul _ _ 1 fun j _ => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by exact_mod_cast entry_abs bits r j)).trans_eq (by simp)
/-- The projection of the errors of a group, and of the tie's vector. -/
theorem projected_group (f : Draw) (bits : Bits) {b : Fin 55} {g : Group} (h : group b = some g) (r : Fin 512) :
    f.projected bits b r = ∑ j : Fin 61440, entry bits r j * flat (f.e g) j + masked f b r := by
  simp only [Draw.projected, h, Option.elim_some, Projection.image, entry_eq, masked]
theorem image_tie (bits : Bits) (γ a : Fin 128 → ℤ) (o : Fin 512 → ℤ) (r : Fin 512) :
    Projection.image bits (tie γ a) o r = ∑ k : Fin 128, entry bits r k * (2 ^ 24 * γ k - weight k * a k) + o r := by
  rw [Projection.image, tie, Regroup.sum_padded (by norm_num)]
  simp only [entry_eq, Fin.val_castLE]
theorem projected_tie (f : Draw) (bits : Bits) (r : Fin 512) : f.projected bits 54 r =
    ∑ k : Fin 128, entry bits r k * (2 ^ 24 * f.gamma k - weight k * f.mask (.auto k)) + masked f 54 r := by
  simp only [Draw.projected, Groups.group_fin_eq_none.2 rfl, Option.elim_none, image_tie, masked, autoOf]
theorem errorWidth_sq {b : Fin 55} {g : Group} (h : group b = some g) :
    errorWidth g ^ 2 = if b.val < 51 then 25.92 else 174.24 * 585 := by
  have := Groups.group_eq_some.1 h
  split_ifs with c
  · rw [Widths.errorWidth_row (by unfold Group.Seed; omega), sq_sqrt (by norm_num)]
  · rw [Widths.errorWidth_seed (by unfold Group.Seed; omega), Widths.seedError_sq]

theorem fits_entry (o : Bool) (bits : Bits) (b : Fin 55) (r : Fin 512) : mean Draw.exact (fun f =>
    ind (2 ^ (if b.val < 51 then 15 else if b.val < 54 then 21 else 37) ≤ |(cover o f).projected bits b r|)) ≤ .ofReal (1 / 2 ^ 70) := by
  cases h : group b with
  | some g =>
    have lt : b.val < 54 := Groups.group_eq_some.1 h ▸ Groups.number_lt g
    have e := entry_sq bits r 61440
    have one := again_m.proxy1 (g := fun f => ((cover o f).projected bits b r : ℝ)) (proxy_form (proxy_e g) fun j => entry bits r j)
      (proxy_at (proxy_masked b) r) fun f f' => by rw [projected_group _ _ h]; push_cast; rfl
    refine le_trans (mean_ind_mono _ fun f _ hf => ?_) (abs_tail one (B := if b.val < 51 then 20000 else 2000000)
      (by split_ifs <;> norm_num) ?_)
    · rw [← Int.cast_abs]
      split_ifs at hf ⊢ <;> exact_mod_cast lt_of_lt_of_le (by norm_num) hf
    · rw [errorWidth_sq h, maskSq]
      push_cast at e
      split_ifs <;> linarith
  | none =>
    obtain rfl := Groups.group_fin_eq_none.1 h
    have e := entry_sq bits r 128
    have g := Widths.gammaWidth_mem
    have g2 : gammaWidth ^ 2 ≤ 18.071 := by nlinarith
    have one := again_m.proxy1 (g := fun f => (2 ^ 30)⁻¹ * ∑ k : Fin 128, (entry bits r k : ℝ) * f.noise k + masked f 54 r)
      (proxy1_mul (proxy_form proxy_noise fun k => entry bits r k) (2 ^ 30)⁻¹) (proxy_at (proxy_masked 54) r) fun f f' => rfl
    refine le_trans (mean_ind_mono _ fun f _ hf => ?_) (abs_tail one (B := 10 ^ 11) (by norm_num) ?_)
    · have near : |2 ^ 30 * (cover o f).projected bits 54 r - (∑ k : Fin 128, entry bits r k * f.noise k + 2 ^ 30 * masked f 54 r)| ≤
          128 * 2 ^ 53 := by
        rw [projected_tie, show masked (cover o f) 54 r = masked f 54 r from rfl, mul_add, add_sub_add_right_eq_sub, mul_sum, ← sum_sub_distrib]
        simp only [mul_left_comm (2 ^ 30 : ℤ), ← mul_sub]
        exact Moved.under_le (fun k => entry_abs ..) (Moved.one_le_card (Fintype.card_fin _) fun k => round_own (cover o f) k)
      have hf' : (2 ^ 37 : ℝ) ≤ |((cover o f).projected bits 54 r : ℝ)| := by exact_mod_cast hf
      have near' : |2 ^ 30 * ((cover o f).projected bits 54 r : ℝ) - (∑ k : Fin 128, (entry bits r k : ℝ) * f.noise k +
          2 ^ 30 * masked f 54 r)| ≤ 128 * 2 ^ 53 := by exact_mod_cast near
      rw [abs_le] at near'
      rw [le_abs] at hf'
      rw [lt_abs]
      exact hf'.imp (fun _ => by linarith [near'.2]) fun _ => by linarith [near'.1]
    · have pos : 0 ≤ ∑ k : Fin 128, (entry bits r k : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have := mul_le_mul g2 e pos (by norm_num)
      rw [show maskSq 54 = 36904 * 10 ^ 15 from rfl]
      push_cast at this
      nlinarith

theorem fits_rare (o : Bool) (U : Finset Party) (bits : Bits) :
    mean draws (fun f => ind (¬ ∀ i ∈ U, Fits ((cover o (f i)).projected bits))) ≤ .ofReal (1 / 1000) := by
  have all := union_le (p := draws) (n := 128 * (55 * 512)) (ι := Party × Fin 55 × Fin 512)
    (by simp only [Fintype.card_prod, Fintype.card_fin, le_refl]) fun y =>
      (mean_at (fun _ => Draw.exact) y.1 _).trans_le (fits_entry o bits y.2.1 y.2.2)
  refine le_trans (mean_ind_mono _ fun f _ hf => ?_) (all.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  by_contra c
  refine hf fun i _ b r => ?_
  have := abs_lt.1 (not_le.1 fun h => c ⟨(i, b, r), h⟩)
  exact ⟨this.1.le, this.2⟩
end Graupel.Keygen.Whole.Rate
