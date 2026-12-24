import Rust.Std.Models
/-! # Cow, ToOwned and the borrows of slices -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- alloc::borrow::ToOwned. -/
structure alloc.borrow.ToOwned (Self Self_Owned : Type) where
  coreborrowBorrowInst : core.borrow.Borrow Self_Owned Self
  to_owned : Self → Result Self_Owned
/-- alloc::borrow::Cow. -/
inductive alloc.borrow.Cow (B Owned : Type) where
  | Borrowed : B → alloc.borrow.Cow B Owned
  | Owned : Owned → alloc.borrow.Cow B Owned
def alloc.borrow.Cow.into_owned {B O : Type} (inst : alloc.borrow.ToOwned B O) : alloc.borrow.Cow B O → Result O
  | .Borrowed b => inst.to_owned b
  | .Owned o => ok o
def alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref {B O : Type} (inst : alloc.borrow.ToOwned B O) :
    alloc.borrow.Cow B O → Result B
  | .Borrowed b => ok b
  | .Owned o => inst.coreborrowBorrowInst.borrow o
def alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow {T : Type} (_ : Type) (v : alloc.vec.Vec T) : Result (Slice T) :=
  ok v.slice
def Array.Insts.CoreBorrowBorrowSlice.borrow {T : Type} {N : Usize} (a : Std.Array T N) : Result (Slice T) :=
  ok a.to_slice
def Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type} (x : T) : Result T := ok x
def Slice.Insts.AllocBorrowToOwnedVec.to_owned {T : Type} (inst : core.clone.Clone T) (s : Slice T) :
    Result (alloc.vec.Vec T) := alloc.slice.Slice.to_vec inst s
