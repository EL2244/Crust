import NistP.Models.Vartime.P384Ifma128Half
import NistP.Models.Vartime.P384Ifma512
import NistP.Protocol.VartimeApi

/-!
# P-384, IFMA-128 and IFMA-512 designs: the variable-time models meet the contracts for sums on public inputs
-/
namespace NistP.Models.Vartime
open NistP.Vartime NistP.Curve

private theorem isJac {P : P384.Point} {X Y Z : P384.F} (h : Rep.jac P X Y Z) : IsJac P X Y Z :=
  let ⟨x, y, a, hZ, eX, eY⟩ := h
  ⟨hZ, x, y, a, eX, eY⟩

private theorem four_inv : 4 * (4 : P384.F)⁻¹ = 1 :=
  mul_inv_cancel₀ (by exact_mod_cast P384.natCast_ne_zero (m := 4) (by omega) (by norm_num))

/-- The IFMA-128 design for lists of steps behind any recoder. -/
noncomputable def P384Ifma128.summer (two : Bool) (top : ℕ) (recode : List ℤ → List PosStep) : Summer P384 192 :=
  .ofCoords [32, if two then 32 else 0, 256, 128] 120 top recode
    (fun p q => P384Ifma128.coreSum two p q (P384Ifma128.pair 0) (P384Ifma128.pair 1) 3⁻¹ 4⁻¹) (fun _ _ => rfl)
    fun h₀ h₁ hs => P384Ifma128.coreSum_shipped (mul_inv_cancel₀ three_ne384) four_inv h₀ (fun _ => h₁) hs

/-- STATUS: P-384, IFMA-128 design: the model of the variable-time sum with half-size numbers, with the stored table,
meets the contract for sums of four multiples. -/
theorem P384Ifma128.isSum4 : IsSum4 (C := P384) 192 fun k₀ k₁ k₂ k₃ good P Q =>
    P384Ifma128.Half.coreHalf P384Ifma128.Half.pair 3⁻¹ 4⁻¹ k₀ k₁ k₂ k₃ good (NistP.Vartime.coords P)
      (NistP.Vartime.coords Q) :=
  fun _ _ _ _ _ _ _ hP hQ hz =>
    (P384Ifma128.Half.coreHalf_correct (mul_inv_cancel₀ three_ne384) four_inv P384Ifma128.Half.constants
      (isAff_coords hP) (isAff_coords hQ) _ _ _ _ _ hz).imp_right fun h _ _ _ _ => isJac h

namespace P384Ifma512

/-- STATUS: P-384, IFMA-512 design: the model of the variable-time `[a] G + [b] P`, with the stored tables,
meets the contract for sums of two multiples. -/
theorem isSum2 : IsSum2 (C := P384) fun a b P => coreMul2 pair a.val b.val (NistP.Vartime.coords P).1 (NistP.Vartime.coords P).2 :=
  fun a b _ hP hz => by
    have := coreMul2_shipped (isAff_coords hP) (ZMod.val_lt a) (ZMod.val_lt b) hz
    rw [val_smul, val_smul] at this
    exact isJac this

/-- STATUS: P-384, IFMA-512 design: the model of the variable-time sum with half-size numbers, with the stored tables,
meets the contract for sums of four multiples. -/
theorem isSum4 : IsSum4 (C := P384) 192 fun k₀ k₁ k₂ k₃ good P Q =>
    coreHalf pair (fun i => ([k₀, k₁, k₂, k₃].getD i 0).natAbs) (fun i => [k₀, k₁, k₂, k₃].getD i 0 < 0) good
      (NistP.Vartime.coords P) (NistP.Vartime.coords Q) :=
  fun k₀ k₁ k₂ k₃ good _ _ hP hQ hz => by
    obtain ⟨hg, h⟩ := coreHalf_correct constants (isAff_coords hP) (isAff_coords hQ) _ _ _ hz
    have e : ∀ k : ℤ, sgn (decide (k < 0)) * (k.natAbs : ℤ) = k := fun k => by
      unfold sgn; split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
    simp only [List.getD_cons_zero, List.getD_cons_succ, e] at h
    exact ⟨hg, fun _ _ _ _ => isJac h⟩

end P384Ifma512
end NistP.Models.Vartime
