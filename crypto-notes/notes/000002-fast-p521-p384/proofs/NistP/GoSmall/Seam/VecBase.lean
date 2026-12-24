import NistP.GoSmall.Seam.Cross
/-! # The Go text of the fields for vector code, for any of them -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool} {P0 : Edge.Program} (prog : ∃ v c, P0 = (pkg arm).program v c) {k : Trace.Call} {p : Prim} (prim : F.prims.lookup k.name = some p)
include prog prim

theorem split_by {name st n l v junk} (act : ActsOn P0 (fn (key name st []) [.x n, .i 9]) (fun _ => True) (Rel.flat C.toParams F (.split n))) (n0 : 0 < n) (c : k.count = 0)
    (bd : Bound F.name (pkg arm) name st p k [cellsAt l n, numberOf v] none) :
    Crosses h lanes (target arm b) k ⟨.split n, [.cells (Link.span l n), .words v], [Link.span l n], 0, junk⟩ := by
  refine crosses_via (pkg_mem arm b) prog (pkg_serving ..) (fun _ => name) st (fun _ => [cellsAt l n, numberOf v]) none prim
    (fun _ _ => ⟨placed_runs (by simp [cellsAt, numberOf]) (by simp [cellsAt, numberOf, Given.runs, Given.data, Given.pointer]), by simp [cellsAt, numberOf, Given.length]⟩) fun R Q sh known a ι ν s _ _ _ =>
      ⟨bd, by simp [Sized, cellsAt, numberOf, Given.data, Given.bytes, Given.elements, Given.length, Link.nine], ?_⟩
  refine ⟨_, _, fun _ => (Link.span l n).map s.mem ++ Link.nine (value s.env v).number, fun o => o 0, Link.span l n, by simp [cellsAt, numberOf], fun X _ _ => ⟨_, rfl, rfl, .on act X, by matched,
    fun z => by simp [fn, inputs, width, input_cells, input_numberOf, List.zipIdx_cons], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
    fun t _ o _ r e => ⟨[], ?_, fun a _ => by simpa using e.rest a, c.symm, nofun, fun i _ => by simp [e.env, cellsAt, numberOf, Given.named, List.zipIdx_cons]⟩⟩
  simp only [] at r
  rw [e.cells 0 _ l n rfl rfl rfl rfl] at r
  simpa [Rel.holds, In.read] using r

theorem merge_by {name st n l} {wv : Bool} (act : ActsOn P0 (fn (key name st []) [.o 9, if wv then .i n else .x n]) (fun _ => True) (Rel.flat C.toParams F (.merge n))) (n0 : 0 < n) (c : k.count = 1)
    (bd : Bound F.name (pkg arm) name st p k [resultAt k.first, cellsAt l n] none) :
    Crosses h lanes (target arm b) k ⟨.merge n, [.cells (Link.span l n)], [], 9, Link.span l n⟩ := by
  refine crosses_via (pkg_mem arm b) prog (pkg_serving ..) (fun _ => name) st (fun _ => [resultAt k.first, cellsAt l n]) none prim
    (fun _ _ => ⟨placed_runs (by simp [cellsAt, resultAt]) (by simp [cellsAt, resultAt, Given.runs, Given.data, Given.pointer]), by simp [cellsAt, resultAt, Given.length]⟩) fun R Q sh known a ι ν s _ _ _ =>
      ⟨bd, by simp [Sized, cellsAt, resultAt, Given.data], ?_⟩
  refine ⟨_, _, fun _ => (Link.span l n).map s.mem, fun o => o 0 ++ if wv then [] else o 1, Link.span l n, by simp [cellsAt, resultAt], fun X _ _ => ⟨_, rfl, by cases wv <;> rfl, .on act X, by cases wv <;> matched,
    fun z => by cases wv <;> simp [fn, inputs, width, input_cells, List.zipIdx_cons], fun o => by cases wv <;> simp [fn, outputs, List.zipIdx_cons], by cases wv <;> simp [fn, changed, cellsAt, resultAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
    fun t _ o _ r e => ⟨[o 0], ?_, fun a j _ => e.rest a j, c.symm, fun j hj => ?_, fun i hi => ?_⟩⟩
  · have l9 : (o 0).length = 9 := by simpa [resultAt, Given.bytes] using e.length 0 _ rfl
    simpa [Rel.holds, Rel.flat, Merges, In.read, List.take_left' l9, List.take_of_length_le l9.le] using r
  · obtain rfl : j = 0 := by simpa using hj
    exact ⟨by simpa [resultAt, Given.bytes] using e.length 0 _ rfl, by simp [e.env, resultAt, cellsAt, Given.named, Rel.data, List.zipIdx_cons]⟩
  · simp [e.env, resultAt, cellsAt, Given.named, List.zipIdx_cons, List.lookup, show (i == k.first) = false by simp [c] at hi ⊢; omega]

def wholeTable (t : ℕ) : Given := { content := .table t }
def digit (d : Trace.Arg) : Given := { content := .word 16 d }

omit prog prim in
theorem input_tableAt (mem env z t n) : (wholeTable t).input mem env z n = (env t).asTable.take n := by
  simp only [Given.input, wholeTable, Given.elements, Nat.zero_div, List.drop_zero, ← List.map_take, List.map_map]
  exact List.map_id'' (fun w => by simp [Nat.mod_eq_of_lt w.isLt]) _

theorem entry_by {name n x y t len d} (act : ActsOn P0 (fn (key name none []) [.x n, .x n, .i len, .w]) (Named F.vec.planes n (len / (2 * F.vec.planes))) (Rel.flat C.toParams F (.entry n len)))
    (n0 : 0 < n) (l0 : 0 < len) (whole : len = 2 * F.vec.planes * (len / (2 * F.vec.planes))) (few : len / (2 * F.vec.planes) ≤ 512) (ap : x + n ≤ y ∨ y + n ≤ x) (hd : ∀ i, d = .int i → 0 ≤ i ∧ i < 2 ^ 63) (c : k.count = 0)
    (bd : Bound F.name (pkg arm) name none p k [cellsAt x n, cellsAt y n, wholeTable t, digit d] none) :
    Crosses h lanes (target arm b) k ⟨.entry n len, [.cells (Link.span x n), .cells (Link.span y n), .table t 0 len, .word d], [Link.span x n, Link.span y n], 0, []⟩ := by
  refine crosses_via (pkg_mem arm b) prog (pkg_serving ..) (fun _ => name) none (fun _ => [cellsAt x n, cellsAt y n, wholeTable t, digit d]) none prim
    (fun _ _ => ⟨placed_runs (by simp [cellsAt, wholeTable, digit]) (by simp [cellsAt, wholeTable, digit, Given.runs, Given.data, Given.pointer]), by simp [cellsAt, wholeTable, digit, Given.length]⟩) fun R Q sh known a ι ν s _ _ pre =>
      ⟨bd, by simp [Sized, cellsAt, wholeTable, digit, Given.data, Given.pointer, Given.bytes, Given.length], ?_⟩
  have inp : ([In.cells (Link.span x n), .cells (Link.span y n), .table t 0 len, .word d].map (·.read s.mem s.env)).flatten =
      (Link.span x n).map s.mem ++ ((Link.span y n).map s.mem ++ ((s.env t).asTable.take len ++ [BitVec.ofNat 64 (value s.env d).number])) := by simp [In.read]
  simp only [Rel.pre, inp] at pre
  have pl := pre.1
  simp only [List.length_append, List.length_map, length_span', List.length_take, List.length_singleton, ← whole] at pl
  have long : len ≤ (s.env t).asTable.length := by omega
  have small : (BitVec.ofNat 64 (value s.env d).number).toNat / 2 < len / (2 * F.vec.planes) := by
    have := pre.2
    rw [← whole, ← List.append_assoc, ← List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [length_span']; omega),
      show 2 * n + len - _ = 0 by simp [length_span']; omega] at this
    exact this
  have word : (digit d).word s.env = (BitVec.ofNat 64 (value s.env d).number).toNat := by
    rw [BitVec.toNat_ofNat] at small ⊢
    have : (digit d).word s.env = (value s.env d).number % 2 ^ 16 := by
      cases d <;> try rfl
      rename_i i
      have := hd i rfl
      simp only [digit, Given.word, value, Data.number]
      omega
    omega
  refine ⟨_, _, fun _ => (Link.span x n).map s.mem ++ ((Link.span y n).map s.mem ++ ((s.env t).asTable.take len ++ [BitVec.ofNat 64 (value s.env d).number])), fun o => o 0 ++ o 1, Link.span x n ++ Link.span y n,
    by simp [cellsAt, wholeTable, digit], fun X _ _ => ⟨_, rfl, rfl, .on act X, ?_,
    fun z => ?_, fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩, fun _ => pre,
    fun u _ o _ r e => ⟨[], ?_, fun a _ => by simpa using e.rest a, c.symm, nofun, fun i _ => by simp [e.env, cellsAt, wholeTable, digit, Given.named, List.zipIdx_cons]⟩⟩
  · have lt : (digit d).word s.env < 2 ^ 64 := word ▸ BitVec.isLt _
    refine ⟨rfl, by simp [cellsAt, wholeTable, digit], ?_, ?_⟩
    · simp only [fn, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.length_nil, List.length_cons, List.zipIdx_cons, List.zipIdx_nil, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ⟨rfl, lt⟩, nofun⟩ <;> simp +contextual [One, cellsAt, wholeTable, Given.pointer, Given.data, Given.runs, Given.bytes, Given.elements] <;> omega
    · simp only [fn, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.length_nil, List.length_cons, List.zipIdx_cons, List.zipIdx_nil, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, List.pairwise_cons]
      exact ⟨⟨fun _ _ _ _ _ _ => .inl (.inl (.inr ⟨y, n, rfl, rfl, .inr ⟨List.cons_ne_nil _ _, List.forall_mem_singleton.2 ap.symm⟩⟩)), fun _ _ _ _ _ _ => .inl (.inr (.inr ⟨x, n, rfl, rfl, .inl rfl⟩)), trivial, nofun⟩,
        ⟨fun _ _ _ _ _ _ => .inl (.inr (.inr ⟨y, n, rfl, rfl, .inl rfl⟩)), trivial, nofun⟩, ⟨trivial, nofun⟩, nofun, .nil⟩
  · have : ∀ z, (digit d).input s.mem s.env z 1 = [BitVec.ofNat 64 (value s.env d).number] := fun _ => by
      rw [show (digit d).input s.mem s.env _ 1 = [.ofNat 64 ((digit d).word s.env)] from rfl, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp [fn, inputs, width, input_cells, input_tableAt, this, List.zipIdx_cons]
  · simp only [] at r
    rw [e.cells 0 _ x n rfl rfl rfl rfl, e.cells 1 _ y n rfl rfl rfl rfl] at r
    simpa [Rel.holds, In.read] using r

end NistP.GoSmall.Seam
