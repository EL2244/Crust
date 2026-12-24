import Witness.Isolated.Handlers
/-! # A byte that a handler wrote leaves the stack area without passing through a register -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Border
open Isa Isa.Core Isa.X86 Executions Handlers
open Stack hiding arm intel ev

/-- The word that is shifted begins four bytes below the stack area. Its second byte is 1, so the flags do not depend on the bytes in the area. -/
def shifts : List Instr := [Stack.intel .sub [.r 4 64, .imm 512], Stack.intel .mov [.mem { base := some 4, disp := -4, size := 4 }, .imm 256],
  Stack.intel .shr [stack (-4), .imm 8]]

/-- Shifts carry the highest byte that the handler wrote, and the byte 1 above it, up to the first byte above the stack area. -/
def climbs : List Instr := [Stack.intel .sub [.r 4 64, .imm 512], Stack.intel .mov [.mem { base := some 4, disp := 384, size := 4 }, .imm 1]] ++
  (List.range 21).map (fun i => Stack.intel .shl [stack (.ofNat 64 (383 + 6 * i)), .imm 48]) ++ [Stack.intel .shl [stack 509, .imm 24]]

/-- `Undisturbed` under a handler that writes ones. -/
abbrev CalmAt (l : List Instr) : Prop := ∀ s t, Calm false l on [[s, t, fun (_ : Nat) (_ : W) => (1 : BitVec 8)]]

theorem not_calm (l : List Instr) (a : W) (outside : ¬(0 < (4096 - a).toNat ∧ (4096 - a).toNat ≤ 512))
    (h : (run (load l) l.length (fun _ _ => 0) (first false)).any (fun x => x.2.all (·.rip != 100) &&
      (trial (load l) (sig false) (modes false) 4096 x.2.length (fun _ _ => 0) (fun _ _ => 1) (first false)).any fun t =>
        t.mem a != x.1.mem a) = true) : ¬CalmAt l := fun c => by
  simp only [Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨x, e, away, t', k, h⟩ := h
  obtain ⟨t, I, -, -, mem⟩ := c x.1 x.2 (steps_iff.2 ⟨_, e⟩) away
  rw [show (4096 : W) = (first false).reg (sig false).sp from rfl, trial_of I] at k
  cases k
  exact (mem a).elim h outside

theorem spills : ¬CalmAt shifts := not_calm _ 3583 (by decide) (by decide +kernel)
theorem rises : ¬CalmAt climbs := not_calm _ 4096 (by decide) (by decide +kernel)

/-- The search accepts the shift of a word inside the area that was written first. -/
theorem twin : CalmAt [Stack.intel .sub [.r 4 64, .imm 512], Stack.intel .mov [stack 0, .imm 256], Stack.intel .shr [stack 0, .imm 8]] := by shown

end PQ.Isolated.Border
