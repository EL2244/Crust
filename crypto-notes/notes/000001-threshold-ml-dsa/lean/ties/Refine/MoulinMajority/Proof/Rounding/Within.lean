import Rust.MoulinMajority.Funs.Rounding
import Rust.Std.Spec
import Mathlib.Tactic
/-! # The bound of the audit, at every count of terms -/
namespace Refine.Moulin.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority

theorem within_iff {x n p a b : ℕ} (hx : x = p * a + b) (hb : b < p) (ha : a < 2 ^ 23) :
    500 * x ^ 2 ≤ 8027 * n * p ^ 2 ↔ 500 * a * a ≤ 8027 * n ∧ 500 * b * (2 * a * p + b) ≤ min (8027 * n - 500 * a * a) (2 ^ 34) * p * p := by
  have e : 500 * x ^ 2 = 500 * a * a * p ^ 2 + 500 * b * (2 * a * p + b) := by rw [hx]; ring
  have top : 500 * b * (2 * a * p + b) ≤ 2 ^ 34 * p * p :=
    calc 500 * b * (2 * a * p + b) ≤ 500 * p * (2 * 2 ^ 23 * p + p) := by gcongr
      _ = (500 * (2 * 2 ^ 23 + 1)) * (p * p) := by ring
      _ ≤ 2 ^ 34 * (p * p) := by gcongr; norm_num
      _ = 2 ^ 34 * p * p := by ring
  have pp : 0 < p ^ 2 := pow_pos (by omega) 2
  rw [e]
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h1 : 500 * a * a ≤ 8027 * n := Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) h) pp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    rw [hd, add_mul, add_le_add_iff_left, pow_two, ← mul_assoc] at h
    refine ⟨h1, ?_⟩
    rw [hd, Nat.add_sub_cancel_left, min_def]; split <;> assumption
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    rw [hd, Nat.add_sub_cancel_left] at h2
    rw [hd, add_mul, add_le_add_iff_left, pow_two, ← mul_assoc]
    exact h2.trans (by gcongr; exact min_le_left _ _)
/-- On sizes under 2^23 P and all counts, the call returns the verdict of the test in exact arithmetic. -/
theorem within_spec (hP : field.P = ok 16476570255361#u64) (left : U128) (terms : Usize) (h : left.val < 16476570255361 * 2 ^ 23) :
    rounding.within left terms ⦃ v => v = true ↔ 500 * left.val ^ 2 ≤ 8027 * terms.val * 16476570255361 ^ 2 ⦄ := by
  unfold rounding.within
  simp only [hP, bind_tc_ok, Std.lift]
  have pp : (UScalar.cast .U128 (16476570255361#u64)).val = 16476570255361 := by rw [UScalar.cast_val_eq]; rfl
  generalize UScalar.cast .U128 (16476570255361#u64) = p at pp
  have tl : terms.val < 2 ^ 64 := by have := terms.hBounds; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  have tt : (UScalar.cast .U128 terms).val = terms.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (tl.trans (by decide))
  generalize UScalar.cast .U128 terms = n at tt
  have mx : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  rw [pp] at ea eb
  have ha : a.val < 2 ^ 23 := by omega
  have hb : b.val < 16476570255361 := by omega
  rw [within_iff (a := a.val) (b := b.val) (by omega) hb ha]
  step as ⟨room, e1⟩
  step as ⟨i2, e2⟩
  have : i2.val * a.val ≤ 500 * 2 ^ 23 * 2 ^ 23 := by rw [e2]; gcongr
  step as ⟨used, e3⟩
  rw [tt] at e1; rw [e2] at e3
  split
  · exact (spec_ok _).2 (iff_of_false (by simp) fun c => by scalar_tac)
  have le : used.val ≤ room.val := by scalar_tac
  step as ⟨i3, e4⟩
  step as ⟨i4, e5⟩
  replace e5 : i4.val = 2 ^ 34 := by rw [e5]; simp [U128.size, U128.numBits]
  have rest : (if i3 < i4 then room - used else 1#u128 <<< 34#i32 : Result U128) ⦃ r => r.val = min (room.val - used.val) (2 ^ 34) ⦄ := by
    split
    · step as ⟨r, e⟩
      rw [min_eq_left (by scalar_tac)]; omega
    · step as ⟨r, e⟩
      rw [min_eq_right (by scalar_tac), e]; simp [U128.size, U128.numBits]
  refine spec_bind rest fun r er => ?_
  have rl : r.val ≤ 2 ^ 34 := er ▸ min_le_right _ _
  step as ⟨i5, e6⟩
  step as ⟨i6, e7⟩
  have : i6.val * p.val ≤ 2 * 2 ^ 23 * 16476570255361 := by rw [e7, pp]; gcongr
  step as ⟨i7, e8⟩
  step as ⟨i8, e9⟩
  have : i5.val * i8.val ≤ 500 * 16476570255361 * (2 * 2 ^ 23 * 16476570255361 + 16476570255361) := by rw [e6, e9, e8]; gcongr
  step as ⟨i9, e10⟩
  have : r.val * p.val ≤ 2 ^ 34 * 16476570255361 := by rw [pp]; gcongr
  step as ⟨i10, e11⟩
  have : i10.val * p.val ≤ 2 ^ 34 * 16476570255361 * 16476570255361 := by rw [e11]; gcongr; exact pp.le
  step as ⟨i11, e12⟩
  rw [decide_eq_true_iff, UScalar.le_equiv, e12, e11, er, e10, e9, e8, e7, e6, pp, e1, e3, and_iff_right (e1 ▸ e3 ▸ le)]
end Refine.Moulin.Audit
