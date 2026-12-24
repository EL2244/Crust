import NistP.Small.Init.Whole
/-! # The calls of the drivers can be made -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 100000

/-- STATUS: witness: for each program, each entry with an array that is read and one that is written, and all words of the first, there is a memory from which the call is made. -/
theorem ready (P : Program) {u : Sum} {a b : ℕ} (ho : u.objs = [⟨8, 8 * a, false⟩, ⟨8, 8 * b, true⟩]) (hp : u.params = [.arr 0 true false, .arr 1 false true]) {w : List W} (l : w.length = a) : ∃ m args, Ready P u m args w := by
  let d := (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)).toArray
  have s : d.size = P.data.length := by simp [d]
  let m : Mem := (d.push ⟨(cellsFor w).toArray, false, 8, none⟩).push ⟨Array.replicate (8 * b) .unset, true, 8, none⟩
  have m0 : m[d.size]? = some ⟨(cellsFor w).toArray, false, 8, none⟩ := by simp [m, Array.getElem_push]
  have m1 : m[d.size + 1]? = some ⟨Array.replicate (8 * b) .unset, true, 8, none⟩ := by simp [m, Array.getElem_push]
  refine ⟨m, [.ptr ⟨d.size, 0, 8 * a, 0⟩, .ptr ⟨d.size + 1, 0, 8 * b, 0⟩], fun g x h => ?_, ?_, ?_⟩
  · have lt : g < P.data.length := (List.getElem?_eq_some_iff.1 h).1
    simp only [m, Array.getElem?_push, Array.size_push, s, if_neg lt.ne, if_neg (show g ≠ P.data.length + 1 by omega)]
    simp [d, h]
  · rw [ho, hp]
    refine ⟨_, _, w, [], rfl, rfl, by simp [Mem.ok, m0, Block.aligned, cellsFor_length, l], nofun, nofun, by simp [Sym.width, l], fun i x e => ⟨x.isLt, fun t ht => ?_⟩, by simp,
      _, _, [], [], rfl, rfl, by simp [Mem.ok, m1, Block.aligned], fun _ => by simp [Mem.opened, m1], fun _ => rfl, by simp, nofun, rfl, rfl⟩
    have := cellsFor_get w i x e t ht
    simpa [Mem.cell, m0, List.getD_eq_getElem?_getD] using this
  · rw [hp]
    refine List.pairwise_pair.2 fun i r w j r' w' p q h h' e e' _ _ => ?_
    cases e; cases e'
    exact ⟨nofun, fun _ _ _ => by simp [Ptr.apart]⟩

/-- STATUS: witness: from such a memory fastp_init over mulx384 (the text is loaded in some env: Across.met_x86), with functions that the assembly performs, ends and makes the curve, for all words of the storage and the work area. -/
theorem init_runs {env} (hl : Isa.Core.Loaded env X86.machine) : ∀ w : List W, w.length = workAt + givenWords → let D := Text.Mulx384.dump 2
    ∃ Y m args u, Ready (written% (Mulx384.maker 2 1)) (entry D (Text.Mulx384.head 2).length) m args w ∧
      Edge.Call (written% (Mulx384.maker 2 1)) Y (entry D (Text.Mulx384.head 2).length).name args m ((entry D (Text.Mulx384.head 2).length).Gives m args u) ∧ Made P384 formatMulx384 D (Text.Mulx384.head 2) (Mulx384.known 2) u := by
  intro w l
  obtain ⟨-, g, -, h⟩ := joined_mulx384 hl 2
  obtain ⟨m, args, r⟩ := ready (written% (Mulx384.maker 2 1)) (u := entry (Text.Mulx384.dump 2) (Text.Mulx384.head 2).length) rfl rfl l
  obtain ⟨u, c⟩ := h (fun _ _ => []) 0 _ _ _ Mulx384.init2 m args w r.1 r.2.1 r.2.2
  exact ⟨_, m, args, u, r, c⟩

end NistP.Small.Init
