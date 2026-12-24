-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.E
import Refine.Flat.Proof.Cuts
import Refine.Flat.Proof.Math.Skip
import Refine.Flat.Proof.Math.Weights
import Rust.FlatVerifyRegistered.Funs.BooleanFixed
/-! # The tables of constants of the zerocheck -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Forms aggregate_flat_verify_registered
open Aggregate.Iop.Fields (K)

/-- The word of the code is this number. -/
abbrev IsW (x : U64) (w : ℕ) : Prop := x.val = w
theorem table_of {ty : UScalarTy} {a : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (h : a.map (·.val) = (List.range n).map f) :
    Pt (fun x w => x.val = w) a n f := by
  have hl : a.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have := List.getElem_of_eq h (i := i) (by simpa [hl] using hi)
  rw [getElem!_pos a i (by omega)]
  simpa using this
theorem IsW.up {x : U64} {w : ℕ} (h : IsW x w) : algebraMap K L (toK x) = up w := by rw [toK, h]

theorem ZK_LOW_is : Pt IsW boolean.fixed.ZK_LOW.val 5 lowW := table_of (by decide +kernel)
theorem ZK_HIGH_is : Pt IsW boolean.fixed.ZK_HIGH.val 16 highW := table_of (by decide +kernel)
theorem DELTA_is : Pt IsW boolean.fixed.DELTA.val 5 dW := table_of (by decide +kernel)
theorem WB0_is : Pt IsW boolean.fixed.WB0.val 25 wb0W := table_of (by decide +kernel)
theorem WO_is : Pt IsW boolean.fixed.WO.val 25 woW := table_of (by decide +kernel)
theorem STEP_is : Pt IsW boolean.fixed.STEP.val 6 (stepW.getD · 0) := table_of (by decide +kernel)
theorem RC_is : Pt IsW boolean.fixed.RC.val 24 fun j => (Aggregate.Circuit.Rounds.Zerocheck.RC.getD j 0).toNat := table_of (by decide +kernel)
theorem RHO_is : Pt (fun (x : Usize) w => x.val = w) boolean.fixed.RHO.val 25 rotOf := by
  unfold boolean.fixed.RHO
  refine table_of ?_
  simp only [Array.make_val, List.map_cons, List.map_nil]
  rfl
theorem ALPHA_is : IsW boolean.fixed.ALPHA (gW 1) := by decide +kernel
theorem R0_is : IsW boolean.fixed.R0 0x9e12502e46a3dfe4 := by decide +kernel
theorem WHAT_is : ∀ k < 6, ∀ h < 64, h < 2 ^ (6 - k) →
    (boolean.fixed.WHAT.val.map (·.val)).getD (128 - 128 >>> k + h) 0 = whatW k h := by decide +kernel
theorem ROUNDS_val : boolean.fixed.ROUNDS.val = 24 := by unfold boolean.fixed.ROUNDS; rfl
theorem UNITS_val : boolean.fixed.UNITS.val = 10 := by unfold boolean.fixed.UNITS; rfl
theorem LOG_WORDS_val : boolean.fixed.LOG_WORDS.val = 13 := by unfold boolean.fixed.LOG_WORDS; rfl
theorem LOG_ROW_SLOTS_val : boolean.fixed.LOG_ROW_SLOTS.val = 8 := by unfold boolean.fixed.LOG_ROW_SLOTS; rfl

theorem what_spec (k h : Usize) (hk : k.val < 6) (hh : h.val < 2 ^ (6 - k.val)) :
    boolean.fixed.what k h ⦃ r => IsW r (whatW k.val h.val) ⦄ := by
  have all : ∀ k < 6, 128 >>> k = 2 * 2 ^ (6 - k) ∧ 2 ≤ 2 ^ (6 - k) ∧ 2 ^ (6 - k) ≤ 64 := by decide
  obtain ⟨e, l, u⟩ := all _ hk
  have : k.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  unfold boolean.fixed.what
  step as ⟨i, hi, _⟩
  have hi : i.val = 128 >>> k.val := hi
  step as ⟨j, hj⟩
  step as ⟨t, ht⟩
  have hl : t.val < boolean.fixed.WHAT.val.length := by simp; omega
  step as ⟨r, hr⟩
  rw [IsW, ← WHAT_is _ hk _ (by omega) hh, ← hi, show 128 - i.val + h.val = t.val by omega, hr]
  rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem hl]
  rfl
theorem lane_after_pi_spec (i : Usize) (hi : i.val < 25) : boolean.fixed.lane_after_pi i ⦃ r => r.val = dst i.val ∧ r.val < 25 ⦄ := by
  unfold boolean.fixed.lane_after_pi dst
  step*
theorem plus_spec (u v : e.E) : e.E.Insts.CoreOpsArithAddAssignE.add_assign u v ⦃ r => toL r = toL u + toL v ⦄ := add_spec u v

end Refine.FlatRegistered.Code
