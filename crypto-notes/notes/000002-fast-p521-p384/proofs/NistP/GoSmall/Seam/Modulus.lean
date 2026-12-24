import NistP.GoSmall.Seam.Cross
/-! # Numbers in nine words -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem sum {a y f} (hy : y matches .dat _ | .const _) :
    Crosses h lanes (target arm b) ⟨"words.add", [.dat a, y], f, 1⟩ ⟨.sum, [.words (.dat a), .words y], [], 9, []⟩ := by
  have act := texts_act (arm := arm) h .sum
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => "words.add") none (p := ⟨[0], false, some 1, ""⟩) (fun _ => [resultAt f (some 1), numberOf (.dat a), numberOf y]) none ?_
    (fun _ _ => ⟨placed_runs (by simp [resultAt, numberOf]) (by simp [resultAt, numberOf, Given.data, Given.pointer]), by simp [resultAt, numberOf, Given.length]⟩) fun R Q sh known _ ι ν s _ _ _ =>
      ⟨.of (n := f + 1) ?_ rfl, by simp [Sized, resultAt, numberOf, Given.bytes, Given.elements, Given.length, Link.nine], ?_⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> cases y <;> first | cases hy; done | (cases arm <;> kernel_rfl)
  · refine ⟨fun _ => True, _, fun _ => Link.nine (value s.env (.dat a)).number ++ Link.nine (value s.env y).number, fun o => o 0, [], by simp [resultAt, numberOf], fun X _ b => ?_, fun _ => trivial,
      fun t _ o v r c => ⟨[o 0], by simpa [Rel.holds, In.read] using r, fun a _ _ => c.rest a nofun, rfl, fun j hj => ?_, fun i hi => ?_⟩⟩
    · by_cases hb : b
      · exact ⟨_, rfl, rfl, .on (act _ (.tail _ (.head _))) X, by simp only [eq_true hb]; matched, fun z => by simp [fn, inputs, width, input_numberOf, List.zipIdx_cons], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, resultAt, Given.runs, List.zipIdx_cons]⟩
      · exact ⟨_, rfl, rfl, .on (act _ (.head _)) X, by simp only [eq_false hb]; matched, fun z => by simp [fn, inputs, width, input_numberOf, List.zipIdx_cons], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, resultAt, Given.runs, List.zipIdx_cons]⟩
    · obtain rfl : j = 0 := by simpa using hj
      exact ⟨by simpa [resultAt, Given.bytes] using c.length 0 _ rfl, by simp [c.env, resultAt, numberOf, Given.named, Rel.data, List.zipIdx_cons]⟩
    · simp [c.env, resultAt, numberOf, Given.named, List.zipIdx_cons, List.lookup, show (i == f) = false by simp at hi ⊢; omega]

end NistP.GoSmall.Seam
