import NistP.Small.A64.Forks
/-! # Between the entries and paciasp -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
set_option maxRecDepth 100000

/-- The instructions that jump or branch to a label among the first n instructions -/
def into (p : Program) (n : ℕ) : List (ℕ × ℕ) := p.code.zipIdx.filterMap fun e => match ((sem e.1).map Micro.next : Option Next) with
  | some (.jump (.sym (.code j))) | some (.branch _ (.sym (.code j))) => if j < n then some (e.2, j) else none
  | _ => none

/-- The labels of code whose addresses adr takes; 0 if it adds a negative number -/
def taken (i : Instr) : List ℕ := if i.mn matches .a (.adr _) then i.ops.filterMap fun | .mem { sym := some (.code j), disp, .. } => some (if disp.toNat < 2 ^ 32 then j else 0) | _ => none else []
/-- All but ret go on, or to a label. -/
def direct (i : Instr) : Bool := i.mn == .a .ret || ((sem i).map Micro.next : Option Next) matches none | some .fall | some (.jump (.sym _)) | some (.branch _ (.sym _))

/-- STATUS: in front of paciasp only x9, x12 and x14 are written, so it signs the caller's x30 with the caller's sp; no other jump, branch or call leads to it or in front of it, adr takes no address there, and only ret goes to an address in a register. -/
theorem signed_once : [0, 5, 10, 15, 20].all (fun e => [(1, 9), (2, 12), (3, 14)].all fun (k, r) =>
      (machine.code[e + k]?.bind sem).any fun μ => μ.acc.isNone && μ.sets.map (·.1) == [xLoc r] && μ.undef.isEmpty && μ.next matches .fall) ∧
    into machine 25 = [(4, 24), (9, 24), (14, 24), (19, 24)] ∧ machine.code.all (fun i => (taken i).all (25 ≤ ·) && direct i) := by decide +kernel

/-- STATUS: behind the interpreter the instructions without effect are five pairs: paciasp, at the target of a call by the interpreter, and autiasp before a return. -/
theorem routines_signed : let l := (machine.code.zipIdx.drop (authAt machine + 1)).filterMap fun e => if e.1.mn == .a .nop then some e.2 else none
    l.length = 10 ∧ (List.range 5).all fun k => (machine.code.take (authAt machine)).any (fun i => i.mn == .a .bl && i.ops == [.label (.code l[2 * k]!)]) &&
      machine.code[l[2 * k + 1]! + 1]?.map (·.mn) == some (.a .ret) := by decide +kernel

end NistP.Small.A64
