import Rust.Std.Models
/-! # More of Option and Result -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
namespace core.option
variable {T U F : Type}
def Option.is_none_or (inst : core.ops.function.FnOnce F T Bool) : Option T → F → Result Bool
  | some x, f => inst.call_once f x
  | none, _ => ok true
def Option.unwrap_or_else (inst : core.ops.function.FnOnce F Unit T) : Option T → F → Result T
  | some x, _ => ok x
  | none, f => inst.call_once f ()
def Option.map_or_else {T U D F : Type} (d : core.ops.function.FnOnce D Unit U) (inst : core.ops.function.FnOnce F T U) :
    Option T → D → F → Result U
  | some y, _, f => inst.call_once f y
  | none, g, _ => d.call_once g ()
def Option.and : Option T → Option U → Result (Option U)
  | some _, y => ok y
  | none, _ => ok none
def Option.or : Option T → Option T → Result (Option T)
  | some x, _ => ok (some x)
  | none, y => ok y
def Option.or_else (inst : core.ops.function.FnOnce F Unit (Option T)) : Option T → F → Result (Option T)
  | some x, _ => ok (some x)
  | none, f => inst.call_once f ()
def Option.xor : Option T → Option T → Result (Option T)
  | some x, none => ok (some x)
  | none, some y => ok (some y)
  | _, _ => ok none
def Option.zip : Option T → Option U → Result (Option (T × U))
  | some x, some y => ok (some (x, y))
  | _, _ => ok none
/-- insert: the new value, and the option with what is left there. -/
def Option.insert (_ : Option T) (x : T) : Result (T × (T → Option T)) := ok (x, some)
def Option.get_or_insert (o : Option T) (x : T) : Result (T × (T → Option T)) := ok (o.getD x, some)
def Option.get_or_insert_with (inst : core.ops.function.FnOnce F Unit T) : Option T → F → Result (T × (T → Option T))
  | some x, _ => ok (x, some)
  | none, f => do let x ← inst.call_once f (); ok (x, some)
/-- replace: the old option, and the new one. -/
def Option.replace (o : Option T) (x : T) : Result (Option T × Option T) := ok (o, some x)
def OptionShared0T.copied (_ : core.marker.Copy T) (o : Option T) : Result (Option T) := ok o
def OptionShared0T.cloned (inst : core.clone.Clone T) : Option T → Result (Option T)
  | some x => do let copy ← inst.clone x; ok (some copy)
  | none => ok none
def OptionOption.flatten : Option (Option T) → Result (Option T)
  | some o => ok o
  | none => ok none
/-- None lies below each Some. -/
def Option.Insts.CoreCmpPartialOrdOption.partial_cmp (inst : core.cmp.PartialOrd T T) :
    Option T → Option T → Result (Option Ordering)
  | none, none => ok (some .eq)
  | none, some _ => ok (some .lt)
  | some _, none => ok (some .gt)
  | some x, some y => inst.partial_cmp x y
end core.option
namespace core.result.Result
variable {T E U F : Type}
def map_or (inst : core.ops.function.FnOnce F T U) : core.result.Result T E → U → F → Aeneas.Std.Result U
  | .Ok x, _, f => inst.call_once f x
  | .Err _, d, _ => .ok d
def unwrap_or_default (inst : core.default.Default T) : core.result.Result T E → Aeneas.Std.Result T
  | .Ok x => .ok x
  | .Err _ => inst.default
def and_then (inst : core.ops.function.FnOnce F T (core.result.Result U E)) :
    core.result.Result T E → F → Aeneas.Std.Result (core.result.Result U E)
  | .Ok x, f => inst.call_once f x
  | .Err e, _ => .ok (.Err e)
def unwrap_or_else (inst : core.ops.function.FnOnce F E T) : core.result.Result T E → F → Aeneas.Std.Result T
  | .Ok x, _ => .ok x
  | .Err e, f => inst.call_once f e
end core.result.Result
