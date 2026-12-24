import Model.AW.True
/-! Sides of tested challenges are small, live, and name one challenge. -/
namespace E2E.AW
open MM Fields Classical Skel PF2 PW
attribute [local irreducible] phNo
variable {B : HBat} {V : Views}

theorem row_at {I : List Nat} {cs : Ch} (p : phNo I < V.vt.length / 3) (n : (nonces I).length ≤ 3) (l : cs.length = 2 * (nonces I).length) {g x}
    (h : (V.rows I cs)[g]? = some x) : g < cs.length ∧ (nonces I)[g / 2]? = some x.1 ∧ V.vt[3 * phNo I + g / 2]? = some (x.2.1 / 2) ∧ x.2.1 % 2 = g % 2 := by
  simp only [Views.rows, withKits, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨c, h1, rfl⟩ := h
  have a := (List.getElem?_eq_some_iff.1 h1).1
  have b : g / 2 < (nonces I).length := by omega
  have d : 3 * phNo I + g / 2 < V.vt.length := by omega
  simp only [Function.comp, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos b, List.getElem?_drop, List.getElem?_eq_getElem b,
    List.getElem?_eq_getElem d, Option.getD_some, Option.some.injEq, true_and]
  omega
theorem row_ok (ok : V.Ok B) {I : List Nat} {cs : Ch} (p : phNo I < V.vt.length / 3) (n : (nonces I).length ≤ 3) (l : cs.length = 2 * (nonces I).length) :
    ∀ y ∈ V.rows I cs, y.1 < 32 ∧ y.2.1 < 160 ∧ V.live (y.2.1 / 2) = true := fun y m => by
  obtain ⟨g, h⟩ := List.getElem?_of_mem m
  obtain ⟨-, a, b, -⟩ := row_at p n l h
  have c := ok.vt.2 _ (List.mem_of_getElem? b)
  obtain ⟨z, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? a)
  unfold nKit at c
  exact ⟨by omega, by omega, c.2⟩
theorem side_one (ok : V.Ok B) {I I' : List Nat} {cs cs' : Ch} (p : phNo I < V.vt.length / 3) (n : (nonces I).length ≤ 3)
    (l : cs.length = 2 * (nonces I).length) (p' : phNo I' < V.vt.length / 3) (n' : (nonces I').length ≤ 3) (l' : cs'.length = 2 * (nonces I').length)
    {g g' : Nat} {x x' : Nat × Nat × Sig.NP Int} (h : (V.rows I cs)[g]? = some x) (h' : (V.rows I' cs')[g']? = some x') (e : x.2.1 = x'.2.1) : phNo I = phNo I' ∧ g = g' := by
  obtain ⟨a1, -, a2, a3⟩ := row_at p n l h
  obtain ⟨b1, -, b2, b3⟩ := row_at p' n' l' h'
  obtain ⟨c1, c2⟩ := List.getElem?_eq_some_iff.1 a2
  obtain ⟨d1, d2⟩ := List.getElem?_eq_some_iff.1 b2
  have := (List.getElem_inj ok.vt.1).1 (c2.trans (e ▸ d2.symm))
  omega

end E2E.AW
