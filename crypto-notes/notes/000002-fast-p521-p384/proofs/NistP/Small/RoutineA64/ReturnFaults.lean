import NistP.Small.RoutineA64.Returns.Times384Found
/-! # Controls: the way through a routine -/
namespace NistP.Small.A64.Routed.Times384
open Isa Isa.Core Isa.X86 Isa.Sym Isa.A64 NistP.Routines.A64.Times384

/-- The check with these instructions, by their places in the routine, in the routine's text and in the whole -/
def with' (l : List (ℕ × Instr)) (steps : ℕ := code.core_2.job.steps) : Bool :=
  let put (p : Program) (e : ℕ) : Program := { p with code := l.foldl (fun c x => c.set (e + x.1) x.2) p.code }
  let (m, o) := (put machine called.entry, put prog 0)
  ways (only quiet m) (only level m) (only quiet o) (only level o) (placed prog machine) code.core.sig { code.core_2.job with steps } 200 called (authOf m called)
def at' (i : ℕ) : Instr := prog.code.getD i trap
def last : ℕ := authOf prog code.core.sig
def nop : Instr := at' 0

/-- the text passes; a return in front of autiasp, a second paciasp, x30 not brought back, sp left lower, a frame made in the middle, a load behind the end of the frame and a store before its making do not. -/
#control returns : with' [] && [with' [(last - 1, at' (last + 1))], with' [(last - 1, at' (last + 1))] (code.core_2.job.steps - 2), with' [(14, nop)], with' [(last - 6, at' (last - 7))], with' [(last - 1, at' (last - 2))],
  with' [(14, at' 1)], with' [(last - 2, at' (last - 1)), (last - 1, at' (last - 2))], with' [(12, at' 14), (14, at' 12)]].all (!·)

end NistP.Small.A64.Routed.Times384
