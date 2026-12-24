import NistP.Small.A64.Whole
import Isa.Include
import NistP.Kernel.For.Small
import NistP.Kernel.Written
/-! # The assembly with which the crate clears registers -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym Isa.A64

a64_program rest "inline.S"
/-- mov r, xzr -/
def zeroes (r : ℕ) : Instr := { mn := .a (.logic .orr false false true r 31 (.reg 31 .lsl 0)) }
/-- mov x18, xzr, which the parser does not take, in front of the rest, which begins with mov x0, xzr -/
written compiled clearing : Program := { rest with code := zeroes 18 :: rest.code }
theorem rest_head : rest.code.head? = some (zeroes 0) := by decide +kernel
program_tables clearing

def clearJob : Job := { entry := 0, regions := [], aligns := [], pre := [(.reg (xLoc 30), .inp 0)], nArg := 0, pub := [], outs := [], steps := clearing.code.length, uses := [] }
/-- x0 to x18, and the low 256 bits of all vector registers -/
def cleared : List Loc := (List.range 19).map xLoc ++ (List.range 32).flatMap fun n => (List.range 4).map (Loc.v n)

def flags : List (Loc × W) := [(nLoc, 0), (zLoc, 1), (cLoc, 1), (vLoc, 0)]

/-- STATUS: clear_x18 and the assembly in clear_registers, as they are on Linux, BSD and bare targets with NEON and without fixed-x18: at their end these registers are zero and the flags constant, from any state;
nothing else is written, and no memory touched.  The compiled code around them is not covered. -/
theorem registers_cleared {env : Env} (hl : Loaded env clearing) : ∃ c f, Isa.Valid env clearing c f (fun _ => True) ∧ c.entry = 0 ∧ c.regions = [] ∧ c.aligns = [] ∧ c.pre = [(.reg (xLoc 30), .inp 0)] ∧
    c.exit = .inp 0 ∧ zeroed cleared c ∧ (∀ e ∈ flags, (Place.reg e.1, Val.c e.2) ∈ c.post) ∧ ∀ e ∈ c.post, e ∈ c.pre ∨ e.1 ∈ (cleared ++ flags.map (·.1)).map Place.reg := by
  have h : (check clearing clearJob).any (fun r => r.2.body.isEmpty && r.1.exit == .inp 0 && zeroed cleared r.1 && flags.all (fun e => r.1.post.contains (.reg e.1, .c e.2)) &&
      r.1.post.all fun e => e == (.reg (xLoc 30), .inp 0) || ((cleared ++ flags.map (·.1)).map Place.reg).contains e.1) = true := by kernel_decide
  obtain ⟨⟨c, f⟩, e, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  have s := check_shape e
  have pre : c.pre = [(.reg (xLoc 30), .inp 0)] := by rw [s]; rfl
  exact ⟨c, f.eval ⟨fun _ _ => [], fun _ _ => True⟩, (check_sound hl e nofun).mono (fun y _ s hs => by simp [h.1.1.1.1] at hs) fun _ _ => rfl, by rw [s]; rfl, by rw [s]; rfl, by rw [s]; rfl, pre,
    h.1.1.1.2, h.1.1.2, h.1.2, fun x hx => (h.2 x hx).imp_left fun k => by rw [pre, k]; exact .head _⟩

end NistP.Small.A64
