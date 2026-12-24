import NistP.Small.A64.Only.Text
import NistP.Small.Check.ReturnA64
import NistP.Kernel.All
/-! # The pages of the stack in front of a routine -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

def lower : Mn := .a (.addsub true false true 32 32 (.imm 4080))
def touch : Mn := .a (.st 8 31 (.off 32 0))
/-- The steps of 4,080 bytes with a store each, at the head of instructions in reverse order -/
def probes : List Mn → Nat
  | a :: b :: r => if a = touch ∧ b = lower then probes r + 1 else 0
  | _ => 0
def movesStack (i : Instr) : Bool := (sem i).all fun μ => (μ.sets.map (·.1) ++ μ.undef).contains A64.spLoc

/-- From the label after the loads to the return of the routines: a store at sp before the first branch; sp changes only by the steps and the instruction in front of a call; the steps in front of the call of each routine reach below its stack, and no label lies among them. -/
def probed (p : Program) (depths : List (String × Nat)) : Bool :=
  let at' (n : String) := (p.labels.lookup ("Lm_" ++ n)).getD 0
  let (a, z) := (at' "routine_loaded", at' "routine_ahead")
  let part : List (Instr × Nat) := (p.code.take z).zipIdx.drop a
  let calls : List (Option Nat × Nat) := depths.map fun d => ((part.find? fun e : Instr × Nat => e.1.mn == .a .bl && e.1.ops == [.label (.code (at' d.1))]).map (·.2), d.2)
  ((part.takeWhile fun e => (sem e.1).any (·.next matches .fall)).any fun e => e.1.mn == touch && p.labels.all fun l => l.2 ≤ a || e.2 < l.2) &&
  part.all (fun e => !movesStack e.1 || e.1.mn == lower || calls.any (·.1 == some (e.2 + 1))) &&
  (part.filter fun e => e.1.mn == .a .bl && e.1.ops != [.label (.code z)]).length == depths.length &&
  calls.all fun (c, s) => c.any fun i => let k := probes ((p.code.take (i - 1)).map (·.mn)).reverse
    s < 4080 * k && p.labels.all fun l => l.2 ≤ i - 1 - 2 * k || i < l.2

def depths : List (String × Nat) := [("fastp384_core_base_a64h_v2_large", 8944), ("fastp384_core_mul_a64_v2", 13920), ("fastp384_core_mul_sve2_int", 17552),
  ("fastp521_core_base_a64_v2_large", 16320), ("fastp521_core_mul_a64_v2", 21632)]

/-- STATUS: in front of each routine the handler stores at sp and then every 4,080 bytes down to below the stack that routines.h gives it, so that no page of 4 KiB is stepped over. -/
theorem routines_probed : probed machine depths = true := by decide +kernel

/-- STATUS: the text without the first store, or without one step, is refused. -/
theorem probed_fails : [0, 1, 2].all (fun n => let l := machine.code.zipIdx.filter (·.1.mn == touch)
    !probed { machine with code := machine.code.set (l[n]!).2 { mn := .a .nop, ops := [] } } depths) = true := by decide +kernel

/-- In the interpreter only the entry and the exit set x29, and only calls lead behind it. -/
def anchored (p : Program) (n : Nat) : Bool := (p.code.take n).zipIdx.all fun e => (sem e.1).all fun μ =>
  (!(μ.sets.map (·.1) ++ μ.undef).contains (A64.xLoc 29) || e.2 + 1 == n || e == ({ mn := .a (.addsub false false true 29 32 (.imm 0)) }, 26)) &&
  match μ.next with
  | .jump (.sym (.code j)) | .branch _ (.sym (.code j)) => j < n || e.1.mn == .a .bl
  | _ => true

/-- STATUS: x29 is the head of the interpreter's frame from the entry to the exit, so that `routines_footed` names its foot. -/
theorem frame_anchored : anchored machine (authAt machine) = true := by kernel_decide

/-- STATUS: a text that moves x29 is refused. -/
theorem anchored_fails : [0, 1].map (fun k => anchored { machine with code := (machine.code.take 27 ++ [{ mn := .a (.addsub true false true (28 + k) 29 (.imm 16)) }, { mn := .a .nop }]) } 29) = [true, false] := by decide +kernel

/-- Outside that part no instruction of the interpreter leads into it, but to its first label, or behind the interpreter. -/
def enclosed (p : Program) (n : Nat) : Bool :=
  let (a, z) := ((p.labels.lookup "Lm_routine_loaded").getD 0, (p.labels.lookup "Lm_routine_ahead").getD 0)
  (p.code.take n).zipIdx.all fun e => a ≤ e.2 && e.2 < z || e.1.ops.all fun | .label (.code j) => j ≤ a || z ≤ j && j < n | _ => true

/-- STATUS: all calls of routines lie in the part that `routines_probed` reads, and it is entered at its head only. -/
theorem probes_enclosed : enclosed machine (authAt machine) = true := by kernel_decide

/-- STATUS: a jump into the part and a call of a routine outside it are refused. -/
theorem enclosed_fails : [(machine.labels.lookup "Lm_routine_not1").getD 0, authAt machine + 2].all (fun j =>
    !enclosed { machine with code := (machine.code.take 40).set 30 { mn := .a .bl, ops := [.label (.code j)] } } (authAt machine)) = true := by decide +kernel

end NistP.Small.A64
