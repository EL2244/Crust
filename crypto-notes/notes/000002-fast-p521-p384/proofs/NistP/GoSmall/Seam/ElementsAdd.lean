import NistP.GoSmall.Seam.Both
/-! # Elements in words -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem cross_add {z x y f} : Crosses h lanes (target arm b) ⟨"element" ++ F.name ++ "." ++ "add", [.cell z, .cell x, .cell y], f, 0⟩ ⟨.add, [.cells (Link.span x F.words), .cells (Link.span y F.words)], [Link.span z F.words], 0, []⟩ := by
  have act := texts_act (arm := arm) h .add
  refine crosses_via (pkg_mem arm b) (text_prog arm .elements) (pkg_serving ..) (fun _ => "element" ++ F.name ++ "." ++ "add") none (p := {}) (fun _ => [cellsAt z F.words, cellsAt x F.words, cellsAt y F.words]) none ?_
    (fun _ _ => ⟨placed_runs (by simp [cellsAt]) (by simp [cellsAt, Given.runs]), by simp [cellsAt, Given.length]⟩) fun R Q sh known a ι ν s e _ _ => ⟨.of (n := f + 0) ?_ rfl, by simp [Sized, cellsAt, Given.data], ?_⟩
  · both h <;> kernel_rfl
  · both h <;> cases arm <;> kernel_rfl
  · have fit : F.fits z x ∧ F.fits z y := by replace e : F.act known _ = _ := e; both h <;> act_at e <;> simpa using e.1
    refine ⟨fun _ => True, Rel.flat C.toParams F .add, fun _ => (Link.span x F.words).map s.mem ++ (Link.span y F.words).map s.mem, fun o => o 0, Link.span z F.words, by simp [cellsAt], fun X _ _ => ?_, fun _ => trivial,
      fun t _ o v r c => ⟨[], ?_, fun a _ => by simpa using c.rest a, rfl, nofun, fun i _ => by simp [c.env, cellsAt, Given.named, List.zipIdx_cons]⟩⟩
    · have go (ps lies) (m : (Text.elements, fn ("element" ++ F.name ++ "." ++ "add") ps lies, fun _ => True) ∈ texts C.toParams F .add) := Acting.on (act _ m) X
      simp only [Forms.fits, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
      both h
      · exact ⟨_, rfl, rfl, go [.o 6, .i 6, .i 6] true (.head _), by simp only [forms384]; matched', fun z => by simp [fn, inputs, width, input_cells, List.zipIdx_cons, forms384], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩
      · simp only [forms521] at fit
        by_cases ex : z = x <;> by_cases ey : z = y
        · exact ⟨_, rfl, rfl, go [.o 9, .on 0, .on 0] false (.tail _ (.tail _ (.tail _ (.head _)))), by subst ex ey; simp only [forms521]; matched', fun z => by simp [fn, inputs, width, input_cells, List.zipIdx_cons, forms521], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩
        · exact ⟨_, rfl, rfl, go [.o 9, .on 0, .i 9] false (.tail _ (.head _)), by subst ex; simp only [forms521]; matched', fun z => by simp [fn, inputs, width, input_cells, List.zipIdx_cons, forms521], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩
        · exact ⟨_, rfl, rfl, go [.o 9, .i 9, .on 0] false (.tail _ (.tail _ (.head _))), by subst ey; simp only [forms521]; matched', fun z => by simp [fn, inputs, width, input_cells, List.zipIdx_cons, forms521], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩
        · exact ⟨_, rfl, rfl, go [.o 9, .i 9, .i 9] false (.head _), by simp only [forms521]; matched', fun z => by simp [fn, inputs, width, input_cells, List.zipIdx_cons, forms521], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩
    · simp only [] at r
      rw [c.cells 0 _ z F.words rfl rfl rfl rfl] at r
      simpa [Rel.holds, In.read] using r

end NistP.GoSmall.Seam
