import Sylvanite.TCB.Ct.Code
import Sylvanite.TCB.Model.Ct
import Sylvanite.TCB.Model.Hide
import Sylvanite.TCB.Model.Public
import Sylvanite.TCB.Model.Select
/-! The models of code/ct are what its code computes, given the primitives of TCB/Ct/Prim.lean. -/
open Aeneas Aeneas.Std

namespace Sylvanite.Impl.Ct
open ct_code

/-- Each model is the translated function. -/
structure ModelsHold [CtTarget] : Prop where
  barrier64 : ct_code.barrier64 = sylvanite_ct.barrier64
  wasm_barrier64 : ct_code.wasm_barrier64 = sylvanite_ct.wasm_barrier64
  barrier32 : ct_code.barrier32 = sylvanite_ct.barrier32
  wasm_barrier32 : ct_code.wasm_barrier32 = sylvanite_ct.wasm_barrier32
  barrier8 : ct_code.barrier8 = sylvanite_ct.barrier8
  wasm_barrier8 : ct_code.wasm_barrier8 = sylvanite_ct.wasm_barrier8
  if_top_bit64 : ct_code.if_top_bit64 = sylvanite_ct.if_top_bit64
  public64 : ct_code.public64 = sylvanite_ct.public64
  public_bool : ct_code.public_bool = sylvanite_ct.public_bool
  public_slice : @ct_code.public_slice = @sylvanite_ct.public_slice
  hide_ref : @ct_code.hide_ref = @sylvanite_ct.hide_ref
  keep : @ct_code.keep = @sylvanite_ct.keep

theorem eq_ok {α} {x : Result α} {a : α} (h : x ⦃ r => r = a ⦄) : x = .ok a := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists h
  rw [e, h]

theorem cast8 (x : U8) : UScalar.cast .U8 (UScalar.cast .U32 x) = x := by
  apply UScalar.eq_of_val_eq; simp

theorem top_bit (t : U64) : t >>> 63#i32 = .ok (if 2 ^ 63 ≤ t.val then 1#u64 else 0#u64) := by
  apply eq_ok
  step as ⟨i, hi⟩
  apply UScalar.eq_of_val_eq
  have := t.hBounds
  rw [hi, Nat.shiftRight_eq_div_pow]
  split <;> simp at * <;> omega

theorem and_ones (x : U64) : x &&& core.num.U64.wrapping_sub 0#u64 1#u64 = x := by
  apply U64.bv_eq_imp_eq
  exact BitVec.and_allOnes (x := x.bv)

theorem and_zero (x : U64) : x &&& core.num.U64.wrapping_sub 0#u64 0#u64 = 0#u64 := by
  apply U64.bv_eq_imp_eq
  exact BitVec.and_zero (x := x.bv)

/-- **The models hold**, on wasm32 and elsewhere. -/
theorem models_hold [CtTarget] : ModelsHold where
  barrier64 := rfl
  wasm_barrier64 := by
    funext x; simp only [wasm_barrier64, prim.wasm, bind_tc_ok]; split <;> rfl
  barrier32 := rfl
  wasm_barrier32 := by
    funext x; simp only [wasm_barrier32, prim.wasm, bind_tc_ok]; split <;> rfl
  barrier8 := by
    funext x; simp only [barrier8, prim.hide32, lift, bind_tc_ok, cast8]; rfl
  wasm_barrier8 := by
    funext x
    simp only [wasm_barrier8, barrier8, prim.wasm, prim.hide32, lift, bind_tc_ok, cast8]; split <;> rfl
  if_top_bit64 := by
    funext t x
    simp only [if_top_bit64, sylvanite_ct.if_top_bit64, prim.wasm, barrier64, prim.hide64, prim.select64, lift,
      top_bit, bind_tc_ok]
    split <;> split <;> simp [and_ones, and_zero]
  public64 := rfl
  public_bool := by
    funext x; cases x <;> simp only [public_bool, public64, check.public, lift, bind_tc_ok] <;> rfl
  public_slice := rfl
  hide_ref := rfl
  keep := by funext T x; simp only [keep, prim.hide_ref, bind_tc_ok]; rfl

end Sylvanite.Impl.Ct
