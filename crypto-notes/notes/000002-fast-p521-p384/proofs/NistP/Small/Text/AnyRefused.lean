import NistP.Small.Text.Any
/-! # Refusals for all values of cpu that choose another field -/
namespace NistP.Small.Text
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym
variable {D : Dump}

/-- As anyCaller, with the second input behind cpu as CHOICE -/
def elseCaller (D : Dump) (head : List ℕ) (a mask value skew : ℕ) (short : Bool) : String :=
  edits (anyCaller D head a mask value skew short) [("  all[CPU] = cpu,", s!"  all[CHOICE] = in[{moreAt D a + 2}], all[CPU] = cpu,")]

/-- STATUS: if the check on paths passes, the call is refused for all values of cpu and lengths that the driver admits, and the output stays as it was. -/
theorem refuses_any {P a n} (lo : outBytes D.form.size a ≤ 8 * (17 + givenWords))
    (c : Walks P rules [] (anyEntry D a n) (refusing (72 + (tableWords D a).1 + (tableWords D a).2.1 + (tableWords D a).2.2) (outBytes D.form.size a))) :
    SmallBase.Words.Acts P (anyEntry D a n) fun x y => y = (untouched D a).eval ⟨fun _ _ => [], fun _ _ => True⟩ x := by
  generalize hf : 72 + _ + _ + _ = first, hb : outBytes _ _ = bytes at c lo
  obtain ⟨ws, _, w, c⟩ := c
  simp only [refusing, List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff] at c
  obtain ⟨v, hv, e, c⟩ := c
  intro Y m args x ld I pw _
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  have g := (w v hv).good (F := F) (Y := Y) (fun _ _ => trivial) rules_ok (by simp)
  refine (g.follows m args x ld I pw (by simp [e])).mono fun _ m' ⟨a1, b, y, ey, q⟩ => ⟨a1, b, y, ey.symm.trans ?_, q⟩
  rw [e, List.length_nil, List.drop_zero, show v.fn.eval F x = _ from bytesBefore_eval (g.sats x) c]
  simp only [untouched, hf, hb, Fn.eval, List.map_append, List.map_map, List.range'_eq_map_range]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have lt := List.mem_range.1 hq
  have S := Seam.sat_map _ (fun _ => rfl) _ _ (Fn.nodes_sat F ⟨first + (17 + givenWords), (List.range (cellsOf bytes)).map fun j => .cat [⟨.n (first + j), 0, 8 * min 8 (bytes - 8 * j)⟩], []⟩ x
    (Seam.wf_map (n := first + (17 + givenWords)) _ _ _ le_rfl fun j hj => by have := List.mem_range.1 hj; simp [Stmt.atoms, Atom.lt]; unfold cellsOf at this; omega)) q (by simpa using lt)
  simp only [List.getElem_range, Stmt.Sat] at S
  refine Eq.trans ?_ S.symm
  simp only [catEval, catNat, Atom.eval, Nat.zero_div, Nat.add_zero]
  rw [Fn.nodes_in F _ x _ (by show _ < first + (17 + givenWords); unfold cellsOf at lt; omega)]

end NistP.Small.Text
