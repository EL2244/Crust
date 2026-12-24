import NistP.GoSmall.Seam.Both
/-! # Elements and numbers -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem cross_words {x f} : Crosses h lanes (target arm b) ⟨"element" ++ F.name ++ "." ++ "words", [.cell x], f, 1⟩ ⟨.words, [.cells (Link.span x F.words)], [], 9, []⟩ := by
  have act := texts_act (arm := arm) h .words
  have w : 0 < F.words := by have := words_pos h; omega
  refine crosses_via (pkg_mem arm b) (text_prog arm .elements) (pkg_serving ..) (fun _ => "element" ++ F.name ++ "." ++ "words") none (p := ⟨[], false, none, "dat"⟩) (fun _ => [resultAt f, cellsAt x F.words]) none (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [cellsAt, resultAt]) (by simp [cellsAt, resultAt, Given.runs, Given.data, Given.pointer]), by simp [cellsAt, resultAt, Given.length]⟩) fun R Q sh known a ι ν s e _ _ =>
      ⟨.of (n := f + 1) (by both h <;> cases arm <;> kernel_rfl) rfl, by simp [Sized, cellsAt, resultAt, Given.data], ?_⟩
  refine ⟨_, _, fun _ => (Link.span x F.words).map s.mem, fun o => o 0, [], by simp [cellsAt, resultAt], fun X _ _ => ⟨_, by simp [fn, key], rfl, .on (act _ (.head _)) X, by matched, fun z => by simp [fn, inputs, width, input_cells, List.zipIdx_cons],
    fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, resultAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
    fun t _ o v r c => ⟨[o 0], by simpa [Rel.holds, In.read] using r, fun a _ _ => c.rest a nofun, rfl, fun j hj => ?_, fun i hi => ?_⟩⟩
  · obtain rfl : j = 0 := by simpa using hj
    exact ⟨by simpa [resultAt, Given.bytes] using c.length 0 _ rfl, by simp [c.env, resultAt, cellsAt, Given.named, Rel.data, List.zipIdx_cons]⟩
  · simp [c.env, resultAt, cellsAt, Given.named, List.zipIdx_cons, List.lookup, show (i == f) = false by simp at hi ⊢; omega]

theorem cross_setWords {z v f} (hv : v matches .dat _ | .const _) : Crosses h lanes (target arm b) ⟨"element" ++ F.name ++ "." ++ "setWords", [.cell z, v], f, 0⟩ ⟨.setWords, [.words v], [Link.span z F.words], 0, []⟩ := by
  have act := texts_act (arm := arm) h .setWords
  have w : 0 < F.words := by have := words_pos h; omega
  refine crosses_via (pkg_mem arm b) (text_prog arm .elements) (pkg_serving ..) (fun _ => "element" ++ F.name ++ "." ++ "setWords") none (p := {}) (fun _ => [cellsAt z F.words, numberOf v]) none (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [cellsAt, numberOf]) (by simp [cellsAt, numberOf, Given.runs, Given.data, Given.pointer]), by simp [cellsAt, numberOf, Given.length]⟩) fun R Q sh known a ι ν s e _ _ =>
      ⟨.of (n := f + 0) (by both h <;> cases v <;> first | cases hv; done | (cases arm <;> kernel_rfl)) rfl, by simp [Sized, cellsAt, numberOf, Given.data, Given.bytes, Given.elements, Given.length], ?_⟩
  refine ⟨_, _, fun _ => Link.nine (value s.env v).number, fun o => o 0, Link.span z F.words, by simp [cellsAt, numberOf], fun X _ _ => ⟨_, by simp [fn, key], rfl, .on (act _ (.head _)) X, by matched, fun z => by simp [fn, inputs, width, input_numberOf, List.zipIdx_cons],
    fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
    fun t _ o v r c => ⟨[], ?_, fun a _ => by simpa using c.rest a, rfl, nofun, fun i _ => by simp [c.env, cellsAt, numberOf, Given.named, List.zipIdx_cons]⟩⟩
  simp only [] at r
  rw [c.cells 0 _ z F.words rfl rfl rfl rfl] at r
  simpa [Rel.holds, In.read] using r

theorem cross_negate {z v f} : Crosses h lanes (target arm b) ⟨"element" ++ F.name ++ "." ++ "negate", [.cell z, .dat v], f, 0⟩ ⟨.negate, [.cells (Link.span z F.words), .word (.dat v)], [Link.span z F.words], 0, []⟩ := by
  have act := texts_act (arm := arm) h .negate
  have w : 0 < F.words := by have := words_pos h; omega
  refine crosses_via (pkg_mem arm b) (text_prog arm .elements) (pkg_serving ..) (fun _ => "element" ++ F.name ++ "." ++ "negate") none (p := {}) (fun _ => [cellsAt z F.words, wordOf 64 (.dat v)]) none (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [cellsAt, wordOf]) (by simp [cellsAt, wordOf, Given.runs, Given.data, Given.pointer]), by simp [cellsAt, wordOf, Given.length]⟩) fun R Q sh known a ι ν s e _ _ =>
      ⟨.of (n := f + 0) (by both h <;> cases arm <;> kernel_rfl) rfl, by simp [Sized, cellsAt, wordOf, Given.data, Given.pointer], ?_⟩
  refine ⟨_, _, fun _ => (Link.span z F.words).map s.mem ++ [.ofNat 64 (value s.env (.dat v)).number], fun o => o 0, Link.span z F.words, by simp [cellsAt, wordOf], fun X _ _ => ⟨_, by simp [fn, key], rfl, .on (act _ (.head _)) X,
    by have := word_lt s.env (.dat v); simp only [wordOf] at this ⊢; matched, fun z => ?_,
    fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
    fun t _ o v r c => ⟨[], ?_, fun a _ => by simpa using c.rest a, rfl, nofun, fun i _ => by simp [c.env, cellsAt, wordOf, Given.named, List.zipIdx_cons]⟩⟩
  · simp [fn, inputs, width, input_cells, List.zipIdx_cons]; simp [Given.input, wordOf, Given.word, ofNat_mod]
  · simp only [] at r
    rw [c.cells 0 _ z F.words rfl rfl rfl rfl] at r
    simpa [Rel.holds, In.read] using r

end NistP.GoSmall.Seam
