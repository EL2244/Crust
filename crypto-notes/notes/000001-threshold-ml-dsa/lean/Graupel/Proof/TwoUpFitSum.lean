import Graupel.Proof.TwoUpSumPlan
import Graupel.Proof.UpFitSum
open Common
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Keys)
export Graupel (Party ZQ)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up
open Classical Finset Function Polynomial
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {P : Finset Party}

theorem columns_add {β : Type} [AddZeroClass β] (v w : Vec 60 β) : lockColumns (v + w) = lockColumns v + lockColumns w := by
  funext i; simp only [lockColumns, Pi.add_apply]; split_ifs <;> simp
theorem columns_smul (c : ZQ) (v : Vec 60 ZQ) : lockColumns (c • v) = c • lockColumns v := by
  funext i; simp only [lockColumns, Pi.smul_apply]; split_ifs <;> simp
theorem columns_sum {ι β : Type} [AddCommMonoid β] (I : Finset ι) (v : ι → Vec 60 β) :
    lockColumns (∑ j ∈ I, v j) = ∑ j ∈ I, lockColumns (v j) := by
  funext i; simp only [lockColumns, Finset.sum_apply]; split_ifs <;> simp

namespace Setup
theorem Fits.weights (h : S.Fits) (t : S.Takes P) (x a) : ∑ j ∈ P, S.roster.lam P j • S.share x a j = x := by
  have few := h.few.trans_le t.2
  have pow (k : ℕ) (hk : k < #P) : ∑ j ∈ P, S.roster.lam P j * S.roster.pt j ^ k = 0 ^ k := by
    simpa [Offsets.Setting.lam] using Offsets.interpolate S.roster.pt P (fun i _ j _ => h.roster.apart i j) (Polynomial.X ^ k) (natDegree_X_pow_le _ |>.trans_lt hk) 0
  have one := pow 0 (by omega)
  simp only [share, smul_add, sum_add_distrib, smul_sum, smul_smul, ← sum_smul, pow_zero, mul_one] at one ⊢
  rw [one, one_smul, sum_comm, sum_eq_zero fun k _ => ?_, add_zero]
  rw [← sum_smul, pow _ (by have := k.2; have : S.t ≤ #P := t.2; omega), zero_pow k.val.succ_ne_zero, zero_smul]
theorem Fits.phase (h : S.Fits) (t : S.Takes P) (κ : Keys E) (a : Fin (S.t - 1) → S.Share) (ct : S.Ct) :
    ∑ j ∈ P, S.phaseShare P (S.share (S.whole κ) a) ct j = S.phase κ ct := by
  simp only [phaseShare, sum_add_distrib, ← mul_sum, h.weights t, Up.Setup.sum_least ((h.nonempty t).mono sdiff_subset)]
  exact add_comm _ _
theorem laneSum_sum (m : LockMatrix) (x : Party → S.R) (π : LockPlace) :
    ∑ j ∈ P, S.laneSum m (x j) π = S.laneSum m (∑ j ∈ P, x j) π := by
  simp only [laneSum, lockDot, ringMul, map_sum, columns_sum, Finset.sum_apply, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun c _ => sum_comm
theorem columns_inRows {D : LockSecret} (h : ∀ i : Fin (4 * 256), 240 ≤ i.val % 256 → D i = 0) (i : Fin (4 * 256)) :
    lockColumns (S.coef (S.inRows D)) i = D i := by
  have := i.2
  rw [inRows, LinearEquiv.apply_symm_apply, lockColumns]
  by_cases c : i.val % 256 < 240
  · rw [dif_pos c, dif_pos (by simp only [lockPosition]; omega)]
    exact congrArg (fun j => ((D j : ℤ) : ZQ)) (Fin.ext (by simp only [lockPosition]; omega))
  · rw [dif_neg c, h i (not_lt.1 c), Int.cast_zero]
end Setup
end Graupel.Proof.Two.Up
