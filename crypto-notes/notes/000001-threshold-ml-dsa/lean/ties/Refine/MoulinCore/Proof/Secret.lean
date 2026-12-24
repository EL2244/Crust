import Mathlib
import Rust.MoulinCore.Funs.Secret
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
/-! # A secret value is the value itself

Secret wipes its value when it is dropped, which the translation does not see, so each of its calls gives the value. -/
namespace Refine.Moulin
open Aeneas Aeneas.Std Result moulin_core

@[simp] theorem secret_deref {T : Type} (W : secret.Wipe T) (x : T) :
    secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
@[simp] theorem secret_deref_mut {T : Type} (W : secret.Wipe T) (x : T) :
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
@[simp] theorem secret_new {T : Type} (W : secret.Wipe T) (x : T) : secret.Secret.new W x = ok x := rfl
end Refine.Moulin
