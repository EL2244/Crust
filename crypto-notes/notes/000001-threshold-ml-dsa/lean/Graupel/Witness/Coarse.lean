import Graupel.Witness.CoarseSpec
/-! # Graupel: the rounding of w to fewer bits -/
namespace Graupel.Coarse
open Common
set_option maxRecDepth 100000
theorem below (d : Fin 6) (n : ℕ) : n % 2 ^ (14 - d.val) % 2 ^ 14 = n % 2 ^ (14 - d.val) :=
  Nat.mod_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
theorem formula : Formula := fun d w i => by simp only [roundCoarse, roundTo, ZMod.val_natCast, below]
theorem low_val (d : Fin 6) (v : Rounded) (i) : (Graupel.lowBits d v i).val = (v i).val % 2 ^ (14 - d.val) := by
  simp only [Graupel.lowBits, ZMod.val_natCast, below]
theorem widen_val (d : Fin 6) (v : Rounded) (i) : (widen d v i).val = 2 ^ d.val * ((v i).val % 2 ^ (14 - d.val)) := by
  have e : (2 : ℕ) ^ 14 = 2 ^ d.val * 2 ^ (14 - d.val) := by rw [← pow_add]; congr 1; omega
  have : widen d v i = ((2 ^ d.val * (v i).val : ℕ) : ZMod (2 ^ 14)) := by simp [widen]
  rw [this, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← e]
theorem forgets : Forgets := fun d v v' => by
  constructor <;> intro h <;> funext i <;> apply ZMod.val_injective <;> have := congrArg (fun x => (x i).val) h
  · simp only [widen_val] at this
    rw [low_val, low_val]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  · simp only [low_val] at this
    rw [widen_val, widen_val, this]
theorem claims : Claims := ⟨formula, by
  have f := formula 5
  simp only [Vectors, List.map, f, ZMod.val_natCast]; decide +kernel, forgets,
  fun w v => ⟨funext fun i => by simp [roundCoarse], by simp [widen], funext fun i => ZMod.val_injective _
    ((low_val 0 v i).trans (Nat.mod_eq_of_lt (ZMod.val_lt _)))⟩⟩
end Graupel.Coarse
