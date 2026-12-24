import NistP.Small.X86.Parts.LeMulx384
import NistP.Small.Check.ExtraOver
/-! # Controls: the checks of the further runs on x86-64 refuse injected faults -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- The dump with a change in the word of the program of run i that is the n-th with this code -/
def edited (i code n : Nat) (g : Nat → Nat) : Dump :=
  let D := Dumps.mulx384
  let l := (D.run i).prog
  { D with extras := D.extras.map fun p => if p == l then p.modify (((List.range p.length).filter fun k => p.getD k 0 % 256 == code).getD n 0) g else p }
/-- The units of one run, found anew -/
def unitsOfRun (r : Run) (wide : Bool) : Done :=
  let F := field "mulx384"
  let test := F.test params384.p params384.n mulx384
  let rs := (askFound machine F).map askReady
  let d := Done.start (F.fns params384.p params384.n mulx384) rs
  (if wide then d.units (firstTest (orBound test)) machine (widenAll machine (boundUnits machine F d Dumps.mulx384 fun _ => [r])) else d.units test machine (findUnits machine F rs [[r]])).getD d
def publicly (D : Dump) (i : Nat) : Bool := settledOk machine (field "mulx384") mulx384_le (unitsOfRun ((D.paced 0).run i) true) D ([0], i)
def handing (D : Dump) (i : Nat) : Bool := outputOk machine (field "mulx384") mulx384_le (unitsOfRun ((D.paced 0).run i) true) D ([0], i)
def eightly (D : Dump) (l : Nat) : Bool := eightOk machine (field "mulx384") mulx384_le (unitsOfRun (((D.paced 0).strided l).run 98) false) D ([0], l)
def moved (k : Nat) (w : Nat) : Nat := w + 10 * 2 ^ k
def bounded (label : String) (q : Instr → Bool) (check : Bool) : Bool :=
  let p := { machine with code := machine.code.set (after machine ((machine.labels.lookup label).getD 0) q) (machine.code.getD ((machine.labels.lookup "fastprun_mulx384").getD 0) default) }
  ((Done.start ((field "mulx384").fns params384.p params384.n mulx384)).units (orBound ((field "mulx384").test params384.p params384.n mulx384)) p [(boundJob p check, [], .inr check)]).isSome

#control passing : (publicly Dumps.mulx384 50 && publicly Dumps.mulx384 59 && handing Dumps.mulx384 61 && handing Dumps.mulx384 38 && eightly Dumps.mulx384 33 &&
  [true, false].all (bounded "Lu_leave" (·.mn == .v .vzeroall))) = true
/-- Another slot is loaded, checked or stored, the programs are others, or n is another number. -/
#control programs : ([publicly (edited 50 2 0 (moved 16)) 50, publicly { Dumps.mulx384 with extras := Dumps.mulx384.extras.reverse } 59, handing (edited 38 3 0 (moved 32)) 38, handing (edited 61 3 0 (moved 32)) 61,
  eightly { Dumps.mulx384 with constants := Dumps.mulx384.constants.modify 40 (· + 2) } 33].all (!·)) = true
/-- A dropped borrow in CHECK and in REDUCE for any bound. -/
#control bounds : (!bounded "Lu_check" (·.mn == .s .sbb) true && !bounded "Lu_reduce" (·.mn == .s .sbb) false) = true

end NistP.Small.X86
