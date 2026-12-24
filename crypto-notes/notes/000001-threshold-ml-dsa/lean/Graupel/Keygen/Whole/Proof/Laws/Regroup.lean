import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Keygen.Whole.Proof.Groups
/-! # Key generation: the tuple from three independent parts, and known vectors moved into centres -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Lattice Matrix
open Checks (Bits Shown P')
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep

namespace Regroup
/-! ## General facts -/
/-- An integer vector added to independent Gaussians moves their centres. -/
theorem mean_indep_shift {ι : Type} [Fintype ι] {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) (t : ι → ℤ) (G : (ι → ℤ) → ℝ≥0∞) :
    mean (indep fun i => gauss (s i) (t i)) G = mean (indep fun i => gauss (s i) 0) fun z => G (t + z) := by
  rw [mean, mean, ← (Equiv.addLeft t).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addLeft, indep_apply, Pi.add_apply]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have h := Gauss.gauss_add_int (hs i) 0 (t i) (t i + z i)
  rwa [zero_add, add_sub_cancel_left] at h

theorem sum_padded {n : ℕ} (hn : n ≤ 61440) (f : Fin 61440 → ℤ) (v : Fin n → ℤ) :
    ∑ j, f j * Checks.padded v j = ∑ k, f (k.castLE hn) * v k := by
  have e : ∑ k, f (k.castLE hn) * v k = ∑ j ∈ univ.map (Fin.castLEEmb hn), f j * Checks.padded v j := by
    rw [sum_map]
    refine sum_congr rfl fun k _ => ?_
    have : Checks.padded v (Fin.castLEEmb hn k) = v k := by
      unfold Checks.padded; rw [dif_pos (by simp)]; rfl
    rw [this]; rfl
  rw [e]
  refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
  rw [Checks.padded, dif_neg fun h => hj (mem_map.2 ⟨⟨j, h⟩, mem_univ _, rfl⟩), mul_zero]

theorem image_split {ι κ : Type} [Fintype ι] (u : κ → ι → Fin 4) (v : ι → ℤ) (o : κ → ℤ) :
    Projection.image u v o = Projection.image u 0 o + Projection.image u v 0 := by
  funext r
  simp only [Projection.image, Pi.add_apply, Pi.zero_apply, mul_zero, sum_const_zero, zero_add, add_zero, add_comm]

/-! ## The widths are not zero -/
theorem le_width (i k : ℕ) : 13.2 * (k : ℝ) ≤ width i [k] := by
  rw [width, chainDeviation, List.map_append, List.sum_append]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num)
  have : 0 ≤ (((List.range' 1 i).map chainWeight).map fun k : ℕ => (k : ℝ) ^ 2).sum :=
    List.sum_nonneg fun y hy => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy; positivity
  simpa using this
theorem third_ne : thirdWidth ≠ 0 := (lt_of_lt_of_le (by norm_num) (le_width 10 49407927)).ne'
theorem tie_ne : tieWidth ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
theorem digit_ne : √(wide ^ 2 - 2 ^ 68) ≠ 0 := by
  have h : (2 ^ 35 : ℝ) ≤ wide := le_trans (by norm_num) (le_width 12 5018819977)
  exact (Real.sqrt_pos.2 (by nlinarith)).ne'

/-! ## The tie -/
variable (P : Public) (x : Place → ℤ)
theorem image_tie (Γ : Gamma) (r : Fin 512) : (Projection.image P.bits (tie Γ (autoOf x)) 0 r : ℝ) =
    (((2 ^ 24 : ℝ) • P.columns 128) *ᵥ fun k => Γ k - aim x k) r := by
  rw [Projection.image, tie, sum_padded (by norm_num), Pi.zero_apply, add_zero, mulVec, dotProduct, Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : Fin.ofNat 61440 k.val = k.castLE (by norm_num) := Fin.ext (Nat.mod_eq_of_lt (by omega))
  simp only [Matrix.smul_apply, Public.columns, entry, e, aim, autoOf, smul_eq_mul]
  push_cast
  ring

theorem elim_add (t v : Fin 512 → ℤ) (f : Group → Fin 512 → ℤ) (b : Fin 55) :
    (group b).elim (t + v) f = (group b).elim v f + if b = 54 then t else 0 := by
  cases h : group b with
  | none => rw [if_pos (Groups.group_fin_eq_none.1 h)]; exact add_comm _ _
  | some g => rw [if_neg fun e => by rw [Groups.group_fin_eq_none.2 e] at h; cases h]; exact (add_zero _).symm

theorem image_elim (t : Fin 61440 → ℤ) (f : Group → Fin 61440 → ℤ) (o : Fin 512 → ℤ) (b : Fin 55) :
    Projection.image P.bits ((group b).elim t f) o =
      Projection.image P.bits ((group b).elim 0 f) o + if b = 54 then Projection.image P.bits t 0 else 0 := by
  cases h : group b with
  | none => rw [if_pos (Groups.group_fin_eq_none.1 h)]; exact image_split ..
  | some g => rw [if_neg fun e => by rw [Groups.group_fin_eq_none.2 e] at h; cases h]; exact (add_zero _).symm

/-- Integer centres of the tie's mask and of the digit sums are offsets. -/
theorem mean_maskedThird (t : Fin 512 → ℤ) (c : Digit → ℤ) (G : Masked → ℝ≥0∞) :
    mean (maskedThird P (fun r => t r) fun d => c d) G = mean (maskedThird P 0 0) fun m =>
      G ⟨fun b => m.shown b + if b = 54 then t else 0, m.second, fun d => c d + m.sums d, m.e⟩ := by
  simp only [maskedThird, mean_bind', mean_pure', Pi.zero_apply]
  refine congrArg _ (funext fun y => congrArg _ (funext fun m' => congrArg _ (funext fun e => congrArg _ (funext fun e' => ?_))))
  rw [mean_indep_shift fun _ => tie_ne]
  refine congrArg _ (funext fun τ => ?_)
  rw [mean_indep_shift fun _ => digit_ne]
  refine congrArg _ (funext fun n => congrArg G ?_)
  congr 1
  · funext b r
    rw [elim_add, Pi.add_apply, Pi.add_apply, add_right_comm]
  · funext d
    rw [Pi.add_apply, add_left_comm]

/-! ## The two equations -/
theorem first : Draw.exact.map (tuple P x) = joined P x (roundedFirst x) (maskedFirst P) := ext_mean fun G => by
  simp only [Draw.exact, joined, roundedFirst, maskedFirst, mean_map, mean_bind', mean_pure']
  refine congrArg _ (funext fun a => congrArg _ (funext fun ν => congrArg _ (funext fun m => congrArg _ (funext fun m₂ => ?_))))
  rw [mean_comm]
  refine congrArg _ (funext fun n => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun e => congrArg _ (funext fun z => congrArg G ?_))
  have same : (⟨a, ν, m, m₂, z, n, e⟩ : Draw).gamma = (⟨a, ν, 0, 0, 0, 0, 0⟩ : Draw).gamma := by
    unfold Draw.gamma; rfl
  simp only [tuple, Masked.of, same, Tuple.mk.injEq, Seen.mk.injEq, true_and, and_true]
  exact ⟨funext fun b => image_elim .., funext fun d => add_assoc ..⟩

theorem second : joined P x (roundedAt (fun p => x p) (aim x)) (maskedThird P 0 0) = staged P x false := ext_mean fun G => by
  simp only [joined, staged, mean_bind', mean_pure', Bool.false_eq_true, if_false]
  refine congrArg _ (funext fun y => ?_)
  rw [← funext (image_tie P x y.2), mean_maskedThird]
  refine congrArg _ (funext fun m => ?_)
  rw [mean_indep_shift fun _ => third_ne]
  rfl
end Regroup

theorem parts3 : Parts3 := fun P x => ⟨Regroup.first P x, Regroup.second P x⟩
end Graupel.Keygen.Whole
