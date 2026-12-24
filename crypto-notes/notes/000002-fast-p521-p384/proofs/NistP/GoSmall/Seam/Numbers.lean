import NistP.GoSmall.Seam.Cross
/-! # Calls on numbers alone -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

/-- All that is given is data without slices. -/
macro "laid_data" : tactic => `(tactic| exact fun _ _ => ⟨placed_runs (by simp [resultAt, numberOf]) (by simp [resultAt, numberOf, Given.data, Given.pointer]), by simp [resultAt, numberOf, Given.length]⟩)
macro "sized_data" : tactic => `(tactic| simp [Sized, resultAt, numberOf, Given.bytes, Given.elements, Given.length, Link.nine])
macro "read_in" : tactic => `(tactic| (intro z; simp [fn, inputs, width, input_numberOf, List.zipIdx_cons]))
macro "read_out" : tactic => `(tactic| (intro o; simp [fn, outputs, List.zipIdx_cons]))
macro "no_cells" : tactic => `(tactic| simp [fn, changed, resultAt, numberOf, Given.runs, List.zipIdx_cons])

variable {h} {T : Target} {pk : Package} {P0 : Edge.Program} {s : St (impl h lanes)} {rel : Link.Rel}

/-- One number is returned through the first parameter, which lies on nothing. -/
theorem via_result {nm name args f} {xs : List Trace.Arg} {lies} (plain : ∀ x y, Rel.holds C.toParams F rel x y ↔ Rel.flat C.toParams F rel x.flatten y.flatten) (num : ∀ y, rel.data y = .num (val 64 y))
    (two : xs.length = 1 ∨ xs.length = 2) (act : ∀ X, Serving T pk X → Acting P0 X (fn nm (.o 9 :: xs.map fun _ => .i 9) lies) (fun _ => True) (Rel.flat C.toParams F rel)) :
    Via T pk P0 nm ⟨name, args, f, 1⟩ ⟨rel, xs.map .words, [], 9, []⟩ s (resultAt f :: xs.map numberOf) none := by
  refine ⟨_, _, fun _ => (xs.map fun x => Link.nine (value s.env x).number).flatten, fun o => o 0, [], by simp +contextual [resultAt, numberOf], fun X sv b => ⟨_, rfl, rfl, act X sv, ?_⟩, fun _ => trivial,
    fun t _ o v r c => ⟨[o 0], (plain ..).2 (by simpa [In.read, Function.comp_def] using r), fun a _ _ => c.rest a nofun, rfl, fun j hj => ?_, fun i hi => ?_⟩⟩
  · match xs, two with
    | [_], _ | [_, _], _ => exact ⟨by matched, by read_in, by read_out, by no_cells⟩
  · obtain rfl : j = 0 := by simpa using hj
    exact ⟨by simpa [resultAt, Given.bytes] using c.length 0 _ rfl, by simp [c.env, resultAt, Given.named, num, List.zipIdx_cons]⟩
  · match xs, two with
    | [_], _ | [_, _], _ => simp [c.env, resultAt, numberOf, Given.named, List.zipIdx_cons, List.lookup, show (i == f) = false by simp at hi ⊢; omega]

/-- One word is returned. -/
theorem via_value {nm name args f x} (plain : ∀ x y, Rel.holds C.toParams F rel x y ↔ Rel.flat C.toParams F rel x.flatten y.flatten) (num : ∀ y, rel.data y = .num (val 64 y))
    (act : ActsOn P0 (fn nm [.i 9] false true) (fun _ => True) (Rel.flat C.toParams F rel)) :
    Via T pk P0 nm ⟨name, args, f, 1⟩ ⟨rel, [.words x], [], 1, []⟩ s [numberOf x] (some f) := by
  refine ⟨_, _, fun _ => Link.nine (value s.env x).number, fun _ => [], [], by simp [numberOf], fun X _ b => ⟨_, rfl, rfl, .on act X, by matched, by read_in, by read_out, by no_cells⟩, fun _ => trivial,
    fun t _ o v r c => ⟨[[v]], (plain ..).2 (by simpa [In.read] using r), fun a _ _ => c.rest a nofun, rfl, fun j hj => ?_, fun i hi => ?_⟩⟩
  · obtain rfl : j = 0 := by simpa using hj
    exact ⟨rfl, by simp [c.env, numberOf, Given.named, num, val, List.zipIdx_cons]⟩
  · simp [c.env, numberOf, Given.named, List.zipIdx_cons, List.lookup, show (i == f) = false by simp at hi ⊢; omega]

end NistP.GoSmall.Seam
