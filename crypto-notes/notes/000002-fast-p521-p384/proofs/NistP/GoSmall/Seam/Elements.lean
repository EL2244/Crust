import NistP.GoSmall.Seam.Both
/-! # Elements in words -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem three {z x y f m rel} (hm : (m, rel) ∈ [("mul", Rel.mul), ("sub", .sub)]) :
    Crosses h lanes (target arm b) ⟨"element" ++ F.name ++ "." ++ m, [.cell z, .cell x, .cell y], f, 0⟩ ⟨rel, [.cells (Link.span x F.words), .cells (Link.span y F.words)], [Link.span z F.words], 0, []⟩ := by
  have act := texts_act (arm := arm) h rel
  refine crosses_via (pkg_mem arm b) (text_prog arm .elements) (pkg_serving ..) (fun _ => "element" ++ F.name ++ "." ++ m) none (p := {}) (fun _ => [cellsAt z F.words, cellsAt x F.words, cellsAt y F.words]) none ?_
    (fun _ _ => ⟨placed_runs (by simp [cellsAt]) (by simp [cellsAt, Given.runs]), by simp [cellsAt, Given.length]⟩) fun R Q sh known a ι ν s _ _ _ => ⟨.of (n := f + 0) ?_ rfl, by simp [Sized, cellsAt, Given.data], ?_⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm <;> rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm <;> rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases arm <;> kernel_rfl
  · have w : 0 < F.words := by have := words_pos h; omega
    have j : (Text.elements, fn ("element" ++ F.name ++ "." ++ m) [.o F.words, .i F.words, .i F.words] true, fun _ => True) ∈ texts C.toParams F rel := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .head _
    refine ⟨_, _, fun _ => (Link.span x F.words).map s.mem ++ (Link.span y F.words).map s.mem, fun o => o 0, Link.span z F.words, by simp [cellsAt], fun X _ _ => ⟨_, by simp [fn, key], rfl, .on (act _ j) X, by matched, fun z => ?_, fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial, fun t _ o v r c => ⟨[], ?_, fun a _ => by simpa using c.rest a, rfl, nofun, fun i _ => by simp [c.env, cellsAt, Given.named, List.zipIdx_cons]⟩⟩
    · simp [fn, inputs, width, input_cells, List.zipIdx_cons]
    · simp only [] at r
      rw [c.cells 0 _ z F.words rfl rfl rfl rfl] at r
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [Rel.holds, In.read] using r

theorem cross_sqr {z x f} (n1 : F.heaviest ≠ 1) : Crosses h lanes (target arm b) ⟨"element" ++ F.name ++ "." ++ "sqr", [.cell z, .cell x], f, 0⟩ ⟨.sqr, [.cells (Link.span x F.words)], [Link.span z F.words], 0, []⟩ := by
  have act := texts_act (arm := arm) h .sqr
  both h; · exact absurd rfl n1
  refine crosses_via (pkg_mem arm b) (text_prog arm .elements) (pkg_serving ..) (fun _ => "element521.sqr") none (p := {}) (fun _ => [cellsAt z 9, cellsAt x 9]) none (by kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [cellsAt]) (by simp [cellsAt, Given.runs]), by simp [cellsAt, Given.length]⟩) fun R Q sh known a ι ν s e _ _ => ⟨.of (n := f + 0) (by cases arm <;> kernel_rfl) rfl, by simp [Sized, cellsAt, Given.data], ?_⟩
  refine ⟨_, _, fun _ => (Link.span x 9).map s.mem, fun o => o 0, Link.span z 9, by simp [cellsAt], fun X _ _ => ⟨_, rfl, rfl, .on (act _ (.head _)) X, by simp only [forms521]; matched, fun z => by simp [fn, inputs, width, input_cells, List.zipIdx_cons, forms521],
    fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
    fun t _ o v r c => ⟨[], ?_, fun a _ => by simpa [forms521] using c.rest a, rfl, nofun, fun i _ => by simp [c.env, cellsAt, Given.named, List.zipIdx_cons]⟩⟩
  simp only [] at r
  rw [c.cells 0 _ z 9 rfl rfl rfl rfl] at r
  simpa [Rel.holds, In.read, forms521] using r

end NistP.GoSmall.Seam
