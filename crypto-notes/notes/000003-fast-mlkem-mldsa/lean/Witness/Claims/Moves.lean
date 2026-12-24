import Challenge
import Proof.Bytes.Moves
import Witness.Claims.Bytes
/-! # Controls on conditional moves in machine code -/
namespace PQ.Bytes.Controls
open Isa Isa.Core Isa.X86 Isa.Link

theorem good_accepted_moves : Moves (text, good) := moves_of (c := default) (by decide +kernel) (by decide) worst (by decide +kernel)

/-- cmovb rax, [rsi] in the place of the move -/
def picking := object ([0x48, 0x0f, 0x42, 0x06] ++ tail)
/-- A byte that the decoder does not read. -/
def unread := object ([0x06] ++ tail)

theorem picking_rejected : ¬Moves (text, picking) := fun h => by
  obtain ⟨y, n, a, b⟩ := h rfl default 0 _ rfl rfl
  have : (X86.decode ([0x48, 0x0f, 0x42, 0x06] ++ tail)).all (·.1.cmovLoad) = true := by decide +kernel
  rw [show X86.decode ([0x48, 0x0f, 0x42, 0x06] ++ tail) = _ from a] at this
  simp [b] at this

theorem unread_rejected : ¬Moves (text, unread) := fun h => by
  obtain ⟨y, n, a, -⟩ := h rfl default 0 _ rfl rfl
  have : (X86.decode ([0x06] ++ tail)).isNone = true := by decide +kernel
  rw [show X86.decode ([0x06] ++ tail) = _ from a] at this
  cases this

/-- The hole over the first instruction can be filled with such a move. -/
theorem filled_rejected : ¬Moves (text, wide) := fun h => by
  obtain ⟨y, n, a, b⟩ := h rfl (fun _ => 0, fun _ _ => 0x06420f48) 0 _ rfl rfl
  have : (X86.decode ([0x48, 0x0f, 0x42, 0x06] ++ tail)).all (·.1.cmovLoad) = true := by decide +kernel
  rw [show X86.decode ([0x48, 0x0f, 0x42, 0x06] ++ tail) = _ from a] at this
  simp [b] at this

open Top in
/-- The claim covers every file for x86-64. -/
theorem every_move (h : Challenge.moves) (e : Challenge.executes) : ∀ p ∈ x86Files, ∃ O, (p, O) ∈ objects ∧ O.a64 = false ∧ Moves (p, O) := by
  have : ∀ x ∈ objects.take x86Files.length, x.2.a64 = false := by decide +kernel
  intro p k
  obtain ⟨x, a, rfl⟩ := List.mem_map.1 (show p ∈ (objects.take x86Files.length).map (·.1) by rwa [List.map_take, e.1, List.take_left' rfl])
  exact ⟨x.2, List.mem_of_mem_take a, this x a, h x (List.mem_of_mem_take a)⟩

end PQ.Bytes.Controls
