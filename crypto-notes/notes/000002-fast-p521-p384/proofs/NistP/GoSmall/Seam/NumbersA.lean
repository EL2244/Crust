import NistP.GoSmall.Seam.Numbers
/-! # words.sub, words.halve -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem cross_diff {a y f} (hy : y matches .dat _ | .const _) :
    Crosses h lanes (target arm b) ⟨"words.sub", [.dat a, y], f, 2⟩ ⟨.diff, [.words (.dat a), .words y], [], 9, []⟩ := by
  have act := texts_act (arm := arm) h .diff
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => "words.sub") none (p := ⟨[0], false, some 2, "dat"⟩) (fun _ => [resultAt f (some 2), numberOf (.dat a), numberOf y]) (some (f + 1)) ?_
    (by laid_data) fun R Q sh known _ ι ν s _ _ _ => ⟨.of (n := f + 2) ?_ rfl, by sized_data, ?_⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> cases y <;> first | cases hy; done | (cases arm <;> kernel_rfl)
  · refine ⟨fun _ => True, _, fun _ => Link.nine (value s.env (.dat a)).number ++ Link.nine (value s.env y).number, fun o => o 0, [], by simp [resultAt, numberOf], fun X _ b => ?_, fun _ => trivial,
      fun t _ o v r c => ⟨[o 0, [v]], by simpa [Rel.holds, In.read] using r, fun a _ _ => c.rest a nofun, rfl, fun j hj => ?_, fun i hi => ?_⟩⟩
    · by_cases hb : b
      · exact ⟨_, rfl, rfl, .on (act _ (.tail _ (.head _))) X, by simp only [eq_true hb]; matched, by read_in, by read_out, by no_cells⟩
      · exact ⟨_, rfl, rfl, .on (act _ (.head _)) X, by simp only [eq_false hb]; matched, by read_in, by read_out, by no_cells⟩
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by simp at hj; omega
      · exact ⟨by simpa [resultAt, Given.bytes] using c.length 0 _ rfl, by simp [c.env, resultAt, numberOf, Given.named, Rel.data, List.zipIdx_cons]⟩
      · exact ⟨rfl, by simp [c.env, resultAt, numberOf, Given.named, Rel.data, val, List.zipIdx_cons, List.lookup, show (f + 1 == f) = false by simp]⟩
    · simp [c.env, resultAt, numberOf, Given.named, List.zipIdx_cons, List.lookup, show (i == f) = false by simp at hi ⊢; omega, show (i == f + 1) = false by simp at hi ⊢; omega]

theorem cross_half {a m f} :
    Crosses h lanes (target arm b) ⟨"words.halve", [.dat a, .const m], f, 1⟩ ⟨.half, [.words (.dat a), .words (.const m)], [], 9, []⟩ := by
  have act := texts_act (arm := arm) h .half
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => "words.halve") none (p := ⟨[0], true, none, ""⟩)
    (fun _ => [{ content := .number (.dat a), size := some 72, back := some (f, .number) }, numberOf (.const m)]) none ?_
    (by laid_data) fun R Q sh known _ ι ν s _ _ _ => ⟨.of (n := f + 1) ?_ rfl, by sized_data, ?_⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> cases arm <;> kernel_rfl
  · refine ⟨fun _ => True, _, fun _ => Link.nine (value s.env (.dat a)).number ++ Link.nine (value s.env (.const m)).number, fun o => o 0, [], by simp [numberOf],
      fun X _ b => ⟨_, rfl, rfl, .on (act _ (.head _)) X, by matched, fun z => ?_, by read_out, by no_cells⟩, fun _ => trivial,
      fun t _ o v r c => ⟨[o 0], by simpa [Rel.holds, In.read] using r, fun a _ _ => c.rest a nofun, rfl, fun j hj => ?_, fun i hi => ?_⟩⟩
    · have := input_number s.mem s.env (z 0) { content := .number (.dat a), size := some 72, back := some (f, .number) } rfl rfl rfl
      simp [fn, inputs, width, input_numberOf, List.zipIdx_cons, this]
    · obtain rfl : j = 0 := by simpa using hj
      exact ⟨by simpa [Given.bytes] using c.length 0 _ rfl, by simp [c.env, numberOf, Given.named, Rel.data, List.zipIdx_cons]⟩
    · simp [c.env, numberOf, Given.named, List.zipIdx_cons, List.lookup, show (i == f) = false by simp at hi ⊢; omega]

end NistP.GoSmall.Seam
