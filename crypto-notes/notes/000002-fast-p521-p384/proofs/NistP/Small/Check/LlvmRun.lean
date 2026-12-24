import NistP.Small.Check.Llvm
/-! # Calls of functions of IR on numbers, for tests of the parser -/
namespace NistP.Small.Llvm
open NistP.Edge

/-- The value of f, or nothing if the run is stuck. -/
def outcome (R : Program × Nat × Names Nat) (f : String) (args : List Nat) (words := 8192) (X : Outside := fun _ _ _ => none) : Option Nat :=
  let P := R.1
  let n := P.data.length
  let w : Array Cell := ([R.2.1, 8 * (32 + room), 0].flatMap fun x => (encode 8 (.int x)).getD []).toArray ++ .replicate (8 * (29 + room + words)) .unset
  let m : Mem := (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Edge.Block)).toArray ++ #[⟨w, true, 8, none⟩, ⟨.replicate (8 * words) .unset, true, 1, none⟩]
  match run P X 10000000 f (.ptr ⟨n, 0, w.size, 0⟩ :: .ptr ⟨n + 1, 0, 8 * words, 0⟩ :: args.map .int) ⟨#[], m, []⟩ with
  | some (.ok (.int v), _) => some v
  | _ => none

def layout : String := "target datalayout = \"e-m:e-i64:64-i128:128-n8:16:32:64-S128\"\n"
/-- @f of the text on a and b -/
def tried (text : String) (a b : Nat) (junk := 0) (strict := false) (aliases := false) : Option Nat := outcome (read (layout ++ text) 0 (fun _ _ => none) strict junk aliases) "@f" [a, b] 256

end NistP.Small.Llvm
