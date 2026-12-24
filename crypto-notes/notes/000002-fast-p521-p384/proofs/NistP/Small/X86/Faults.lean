import NistP.Small.X86.Parts.LeIfma384
import NistP.Small.X86.Parts.LeMulx384
/-! # Controls: the check of a whole call refuses injected faults -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

def at' (label : String) (k : Nat) : Nat := (machine.labels.lookup label).getD machine.code.length + k
/-- The machine with instruction i replaced by instruction j. -/
def swap (i j : Nat) : Program := { machine with code := machine.code.set i (machine.code.getD j default) }
def nop : Nat := at' "fastprun_ifma384" 0
def first (label : String) (q : Instr → Bool) : Nat := after machine (at' label 0) q

def unitsFor (p : Program) (f : String) (l : List Run) : Option Done :=
  let w := (invertWords (l.take 1)).map read
  let (t, rs) := if f == "ifma384" then (ifma384, (pairWords (l.take 1)).map (fun x => (Inv52.pairFound machine params384 (fun w => Inv52.pairPassFound machine (.of params384 w)) x).ready) ++
      w.map fun x => (Inv52.invertFound machine false (Inv52.passFound machine false) x).ready)
    else (mulx384, w.map fun x => (invertFound machine (passesFound machine params384) x).ready)
  let rs := (askFound machine (field f)).map askReady ++ rs
  (unitsOf p (field f) params384.p params384.n t rs (findUnits p (field f) rs [l])).filter fun d => d.ok && (askFound machine (field f)).all (askOk p (field f))
def accepts (p : Program) (f : String) (D : Dump) (vs : List Nat := [0]) (i : Nat := 0) : Bool :=
  (unitsFor p f (vs.map fun v => (D.paced v).run i)).any fun d => caseOk p (field f) (if f == "ifma384" then ifma384_le else mulx384_le) d D (vs, i)

/-- A word of program 0, counted from its end, changed. -/
def edit (D : Dump) (k : Nat) (g : Nat → Nat) : Dump := { D with programs := D.programs.modify 0 fun l => l.modify (l.length - k) g }

/-- A LOAD, which changes no result, before END. -/
def late : Dump := { Dumps.ifma384 with programs := Dumps.ifma384.programs.modify 0 fun l => l.dropLast ++ [2 + 48 * 256 + slot 20 * 2 ^ 16, l.getLastD 0] }

def quiet (p : Program) : Bool := (unitsFor p "mulx384" [digestRun Dumps.mulx384 33]).any fun d => [false, true].all (quietOk p (field "mulx384") mulx384_le d Dumps.mulx384 33)

end NistP.Small.X86
