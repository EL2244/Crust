import Rust.Std.Models
/-! # == and != between arrays, slices and vectors, and three small calls -/
open Aeneas Aeneas.Std Result
/-- One length and equal items. -/
def core.cmp.sameList {T U : Type} (inst : core.cmp.PartialEq T U) (a : List T) (b : List U) : Result Bool :=
  if a.length = b.length then core.cmp.listEq inst a b else ok false
def Array.Insts.CoreCmpPartialEqSlice.eq {T U : Type} {N : Usize} (inst : core.cmp.PartialEq T U) (a : Std.Array T N) (s : Slice U) :
    Result Bool := core.cmp.sameList inst a.val s.val
def Array.Insts.CoreCmpPartialEqSlice.ne {T U : Type} {N : Usize} (inst : core.cmp.PartialEq T U) (a : Std.Array T N) (s : Slice U) :
    Result Bool := (!·) <$> core.cmp.sameList inst a.val s.val
def Slice.Insts.CoreCmpPartialEqArray.eq {T U : Type} {N : Usize} (inst : core.cmp.PartialEq T U) (s : Slice T) (a : Std.Array U N) :
    Result Bool := core.cmp.sameList inst s.val a.val
def Slice.Insts.CoreCmpPartialEqArray.ne {T U : Type} {N : Usize} (inst : core.cmp.PartialEq T U) (s : Slice T) (a : Std.Array U N) :
    Result Bool := (!·) <$> core.cmp.sameList inst s.val a.val
def Slice.Insts.CoreCmpPartialEqVec.eq {T U : Type} (_ : Type) (inst : core.cmp.PartialEq T U) (s : Slice T) (v : alloc.vec.Vec U) :
    Result Bool := core.cmp.sameList inst s.val v.val
def alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq {T U : Type} (_ : Type) {N : Usize} (inst : core.cmp.PartialEq T U)
    (v : alloc.vec.Vec T) (a : Std.Array U N) : Result Bool := core.cmp.sameList inst v.val a.val
def alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.eq {T U : Type} (_ : Type) (inst : core.cmp.PartialEq T U)
    (v : alloc.vec.Vec T) (s : Slice U) : Result Bool := core.cmp.sameList inst v.val s.val
def alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne {T U : Type} (_ : Type) (inst : core.cmp.PartialEq T U)
    (v : alloc.vec.Vec T) (s : Slice U) : Result Bool := (!·) <$> core.cmp.sameList inst v.val s.val
def core.option.Option.unwrap_or_default {T : Type} (inst : core.default.Default T) : Option T → Result T
  | some x => ok x | none => inst.default
def core.result.Result.err {T E : Type} : core.result.Result T E → Aeneas.Std.Result (Option E)
  | .Ok _ => .ok none | .Err e => .ok (some e)
def core.slice.raw.from_ref {T : Type} (x : T) : Result (Slice T) := ok (.from [x] (by scalar_tac))
