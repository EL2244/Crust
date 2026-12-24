import Rust.Std.Extra.NonZero
/-! # core::num::NonZero: new, get, clone and division -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- The content of a NonZeroU32 is a word that is not zero. -/
def core.num.niche_types.NonZeroU32Inner : Type := {x : U32 // x.val ≠ 0}
/-- The content of a NonZeroUsize is a word that is not zero. -/
def core.num.niche_types.NonZeroUsizeInner : Type := {x : Usize // x.val ≠ 0}
/-- The trait of numbers that have a form with no zero, by the two ways between the forms. -/
structure core.num.nonzero.ZeroablePrimitive (Self Inner : Type) where
  make : Self → Option Inner
  read : Inner → Self
def U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner :
    core.num.nonzero.ZeroablePrimitive U64 core.num.niche_types.NonZeroU64Inner :=
  ⟨fun x => if h : x.val ≠ 0 then some ⟨x, h⟩ else none, fun x => x.val⟩
def U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner :
    core.num.nonzero.ZeroablePrimitive U32 core.num.niche_types.NonZeroU32Inner :=
  ⟨fun x => if h : x.val ≠ 0 then some ⟨x, h⟩ else none, fun x => x.val⟩
def Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner :
    core.num.nonzero.ZeroablePrimitive Usize core.num.niche_types.NonZeroUsizeInner :=
  ⟨fun x => if h : x.val ≠ 0 then some ⟨x, h⟩ else none, fun x => x.val⟩
def core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone (x : core.num.niche_types.NonZeroU64Inner) :
    Result core.num.niche_types.NonZeroU64Inner := ok x
def core.num.niche_types.NonZeroU32Inner.Insts.CoreCloneClone.clone (x : core.num.niche_types.NonZeroU32Inner) :
    Result core.num.niche_types.NonZeroU32Inner := ok x
def core.num.niche_types.NonZeroUsizeInner.Insts.CoreCloneClone.clone (x : core.num.niche_types.NonZeroUsizeInner) :
    Result core.num.niche_types.NonZeroUsizeInner := ok x
namespace core.num.nonzero.NonZero
variable {T Inner : Type}
def new (inst : ZeroablePrimitive T Inner) (x : T) : Result (Option (NonZero T Inner)) := ok (inst.make x)
def get (inst : ZeroablePrimitive T Inner) (x : NonZero T Inner) : Result T := ok (inst.read x)
def Insts.CoreCloneClone.clone (_ : ZeroablePrimitive T Inner) (x : NonZero T Inner) : Result (NonZero T Inner) := ok x
end core.num.nonzero.NonZero
/-- u64 / NonZeroU64. -/
def U64.Insts.CoreOpsArithDivNonZeroU64NonZeroU64InnerU64.div (x : U64)
    (y : core.num.nonzero.NonZero U64 core.num.niche_types.NonZeroU64Inner) : Result U64 := x / y.val
