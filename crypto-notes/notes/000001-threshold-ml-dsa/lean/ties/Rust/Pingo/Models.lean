import Rust.Std.Funs
/-! # Calls of the standard library that the crate pingo makes -/
open Aeneas Aeneas.Std Result

/-- usize::count_ones and u8::wrapping_neg, as for the other words. -/
def core.num.Usize.count_ones (x : Usize) : Result U32 :=
  ok ⟨BitVec.ofNat 32 ((List.range 64).filter x.val.testBit).length⟩
def core.num.U8.wrapping_neg (x : U8) : Result U8 := ok ⟨-x.bv⟩
/-- u16::wrapping_neg, i32::wrapping_abs, and i64::isqrt, which panics below zero. -/
def core.num.U16.wrapping_neg (x : U16) : Result U16 := ok ⟨-x.bv⟩
def core.num.I32.wrapping_abs (x : I32) : Result I32 := ok ⟨x.bv.abs⟩
def core.num.I64.isqrt (x : I64) : Result I64 := if x.val < 0 then fail .panic else ok ⟨BitVec.ofNat 64 (Nat.sqrt x.val.toNat)⟩
/-- clear leaves no item. -/
def alloc.vec.Vec.clear {T : Type} (_ : Type) (_ : alloc.vec.Vec T) : Result (alloc.vec.Vec T) := ok (alloc.vec.Vec.new T)
/-- extend pushes each item of the iterator. -/
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend {T : Type} (_ : Type) {I J : Type}
    (inst : core.iter.traits.collect.IntoIterator I T J) (v : alloc.vec.Vec T) (i : I) : Result (alloc.vec.Vec T) := do
  let j ← inst.into_iter i
  loop (fun (j, v) => do
    let (o, j) ← inst.iteratorInst.next j
    match o with
    | none => ok (.done v)
    | some x => do let v ← alloc.vec.Vec.push v x; ok (.cont (j, v))) (j, v)

namespace pingo
/-- to_le_bytes on a signed word gives the bytes of its two's complement. Aeneas's own model gives signed bytes (its pull request 1355). -/
def core.num.I64.to_le_bytes (x : I64) : Array U8 8#usize := core.num.U64.to_le_bytes (IScalar.hcast .U64 x)
def core.num.I128.to_le_bytes (x : I128) : Array U8 16#usize := core.num.U128.to_le_bytes (IScalar.hcast .U128 x)
/-- What black_box returns: its argument, and on the two types that the crate lends to it, also the end of the loan. -/
class Boxed (T : Type) (R : outParam Type) where
  box : T → R
instance (priority := low) Boxed.value {T : Type} : Boxed T T := ⟨id⟩
instance Boxed.loan : Boxed (Array I32 16#usize) (Array I32 16#usize × (Array I32 16#usize → Array I32 16#usize)) :=
  ⟨fun a => (a, id)⟩
instance Boxed.loanRuns : Boxed (Array (Array U32 32#usize) 8#usize)
    (Array (Array U32 32#usize) 8#usize × (Array (Array U32 32#usize) 8#usize → Array (Array U32 32#usize) 8#usize)) := ⟨fun a => (a, id)⟩
def core.hint.black_box {T R : Type} [Boxed T R] (x : T) : Result R := ok (Boxed.box x)
end pingo
