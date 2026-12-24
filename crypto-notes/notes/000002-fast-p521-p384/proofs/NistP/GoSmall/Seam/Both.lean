import NistP.GoSmall.Seam.Cross
/-! # Tactics for the two curves -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

set_option hygiene false in
macro "both" h:ident : tactic => `(tactic| rcases id $h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩)

open Tie in
macro "matched'" : tactic => `(tactic| (simp +contextual [Match, One, Two, Sep, Through, fn, cellsAt, numberOf, resultAt, Given.pointer, Given.data, Given.runs, Given.bytes, Given.elements, Link.nine, List.zipIdx_cons, -Prod.forall] <;> try omega))

def wordOf (bits : ℕ) (x : Trace.Arg) : Given := { content := .word bits x }
theorem word_lt (env x) : (wordOf 64 x).word env < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem ofNat_mod (n : ℕ) : BitVec.ofNat 64 (n % 18446744073709551616) = .ofNat 64 n := BitVec.eq_of_toNat_eq (by simp)

/-- `bound` in two steps: what depends on the names alone, and the arguments. -/
theorem Bound.split {curve P name static p} {k : Call} {S g n gs r} (d : Decl) (f : P.funcs.find? (·.name == name) = some d) (body : (d.body != .none) = true)
    (s : site P d static k.name = some S) (own : (S.forms.filterMap fun | .glob g _ => some g | _ => none) = [] ∧ static = none) (a : hand P p k S S.forms.zipIdx k.args k.first = some (g, n))
    (i : S.into = none) (v : S.value = false) (res : p.result = "") (l : g.length = S.params.length) (m : (List.range S.params.length).mapM (g.lookup ·) = some gs) (c : n = k.first + k.count) (hr : r = none) : Bound curve P name static p k gs r := by
  refine ⟨d, List.mem_of_find?_eq_some f, by simpa using List.find?_some f, by simpa using body, ?_⟩
  exact Option.bind_eq_some_iff.2 ⟨S, s, Option.bind_eq_some_iff.2 ⟨(), if_pos (by rw [own.2]; erw [own.1]; simp), Option.bind_eq_some_iff.2 ⟨(g, n), a, Option.bind_eq_some_iff.2 ⟨(), if_pos (by simp [i, v, res, c]),
    Option.bind_eq_some_iff.2 ⟨(), if_pos (by simp [i, l]), Option.bind_eq_some_iff.2 ⟨gs, by simpa [i] using m, by simp [v, hr]⟩⟩⟩⟩⟩⟩

def tableAt (h off : ℕ) : Given := { content := .table h, off := 8 * off }
theorem input_table (mem env z t off n) : (tableAt t off).input mem env z n = ((env t).asTable.drop off).take n := by
  simp only [Given.input, tableAt, Given.elements, Nat.mul_div_cancel_left _ (show 0 < 8 by decide), ← List.map_drop, ← List.map_take, List.map_map]
  exact List.map_id'' (fun w => by simp [Nat.mod_eq_of_lt w.isLt]) _

end NistP.GoSmall.Seam
