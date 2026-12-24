import Gyre.Async.Proof.Model.Count
import Gyre.Async.Proof.Model.OpeningVals

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

omit [DecidableEq A] in
theorem committeeOk_spec (c : Ctx K A P) (r : Committee P) : c.committeeOk r = true ↔
    r.ps.Nodup ∧ (3 ≤ r.n ∧ r.n ≤ 128) ∧ (1 ≤ r.f ∧ 2 * r.f + 1 ≤ r.t ∧ r.t ≤ r.n) ∧ 2 * r.n ≤ c.I.N ∧
      (r.ps.filter c.cor).length ≤ r.f := by
  simp [Ctx.committeeOk, and_assoc]

theorem positionSet_spec {n : ℕ} {js : List ℕ} : positionSet n js = true ↔ js.Nodup ∧ ∀ j ∈ js, 1 ≤ j ∧ j ≤ n := by
  simp [positionSet]

theorem party_of_positionIn {s : Sid P A} {p : P} {j : ℕ} (h : positionIn s.committee p = some j) : s.party j = some p := by
  simp only [positionIn, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hp, rfl⟩ := h
  simp [Sid.party, Committee.party, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hp)]

theorem positions_le (c : Ctx K A P) {s : Sid P A} (hr : c.committeeOk s.committee = true) {js : List ℕ}
    (hjs : positionSet s.n js = true) : (∀ j ∈ js, j ≤ c.I.N) ∧ s.f ≤ c.I.N := by
  obtain ⟨-, -, h4, hN, -⟩ := (committeeOk_spec c _).1 hr
  obtain ⟨-, hin⟩ := positionSet_spec.1 hjs
  refine ⟨fun j hj => ?_, ?_⟩
  · have := (hin j hj).2
    unfold Sid.n at this
    omega
  · unfold Sid.f
    omega

theorem positions_map_party {α : Type} (r : List α) :
    (List.range' 1 r.length).map (fun j => r[j - 1]?) = r.map some := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_range', List.getElem?_eq_getElem (by simpa using h2 : i < r.length)]

theorem honest_count (c : Ctx K A P) {s : Sid P A} (hr : c.committeeOk s.committee = true) {js : List ℕ}
    (hjs : positionSet s.n js = true) : js.length ≤ (js.filter fun j => c.honest s j).length + s.f := by
  obtain ⟨hnd, hin⟩ := positionSet_spec.1 hjs
  obtain ⟨_, _, _, _, hcor⟩ := (committeeOk_spec c _).1 hr
  have h1 : js.countP (fun j => !c.honest s j) ≤ (List.range' 1 s.n).countP (fun j => !c.honest s j) :=
    Alg.countP_le_of_subset _ hnd fun j hj => List.mem_range'_1.2 ⟨(hin j hj).1, by have := (hin j hj).2; omega⟩
  have h2 : (List.range' 1 s.n).countP (fun j => !c.honest s j) = s.committee.ps.countP c.cor := by
    rw [List.countP_congr (q := fun j => (s.committee.ps[j - 1]?).any c.cor)]
    · have e : (fun j => Option.any c.cor s.committee.ps[j - 1]?) =
          (fun o : Option P => o.any c.cor) ∘ (fun j => s.committee.ps[j - 1]?) := rfl
      rw [e, ← List.countP_map, Sid.n, Committee.n, positions_map_party, List.countP_map]
      rfl
    · intro j hj
      have hj' := List.mem_range'_1.1 hj
      have hlt : j - 1 < s.committee.ps.length := by unfold Sid.n Committee.n at hj'; omega
      simp [Ctx.honest, Sid.party, Committee.party, show j ≠ 0 by omega, List.getElem?_eq_getElem hlt]
  have h3 : s.committee.ps.countP c.cor ≤ s.f := by
    rw [List.countP_eq_length_filter]
    exact hcor
  have h4 := List.length_eq_countP_add_countP (l := js) (fun j => c.honest s j)
  have h5 : List.countP (fun a => decide ¬c.honest s a = true) js = List.countP (fun j => !c.honest s j) js :=
    List.countP_congr fun j _ => by simp
  have h6 : List.countP (fun j => c.honest s j) js = (List.filter (fun j => c.honest s j) js).length := by
    rw [List.countP_eq_length_filter]
  omega

theorem honest_many (c : Ctx K A P) {s : Sid P A} (hr : c.committeeOk s.committee = true) {js : List ℕ}
    (hjs : positionSet s.n js = true) (hl : 2 * s.f + 1 ≤ js.length) :
    s.f < (js.filter fun j => c.honest s j).length := by
  have := honest_count c hr hjs
  omega

theorem exists_honest (c : Ctx K A P) {s : Sid P A} (hr : c.committeeOk s.committee = true) {js : List ℕ}
    (hjs : positionSet s.n js = true) (hl : 2 * s.f + 1 ≤ js.length) : ∃ h ∈ js, c.honest s h = true := by
  obtain ⟨h, hh⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt (honest_many c hr hjs hl))
  exact ⟨h, List.mem_filter.1 hh⟩

theorem atPosition_true (c : Ctx K A P) {f m : ℕ} {js G : List ℕ} {vec T : ℕ → List A}
    (hT : PolyList K f T) (hG : G.Nodup) (hGN : ∀ h ∈ G, h ≤ c.I.N) (hGl : f < G.length)
    (hGjs : ∀ h ∈ G, h ∈ js) (hv : ∀ h ∈ G, vec h = T h) (hon : c.onDeg f m js vec = true) (j : ℕ) :
    c.atPosition f m js vec j = T j := by
  simp only [Ctx.onDeg, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at hon
  obtain ⟨h0, h0G⟩ : ∃ h0, h0 ∈ G := List.exists_mem_of_length_pos (by omega)
  have hm : m = (T j).length := by
    rw [← (hon h0 (hGjs h0 h0G)).1, hv h0 h0G, polyList_length hT h0 j]
  have key : ∀ k < m, c.I.interp (js.take (f + 1)) (fun h => (vec h).getD k 0) j = (T j).getD k 0 := by
    intro k hk
    have hP : IsPoly K f (c.I.interp (js.take (f + 1)) (fun h => (vec h).getD k 0)) :=
      (interp_isPoly c.I _ _).mono (by simp only [List.length_take]; omega)
    have e := isPoly_ext c.I hP (polyList_getD hT k) hG hGN hGl fun h hh => by
      rw [← (hon h (hGjs h hh)).2 k hk, hv h hh]
    exact congrFun e j
  unfold Ctx.atPosition
  apply List.ext_getElem (by simp [hm])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [key k (by simpa using h1)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem atPosition_honest (c : Ctx K A P) {s : Sid P A} (hr : c.committeeOk s.committee = true) {js : List ℕ} {m : ℕ}
    {vec T : ℕ → List A} (hT : PolyList K s.f T) (hjs : positionSet s.n js = true) (hl : 2 * s.f + 1 ≤ js.length)
    (hv : ∀ h ∈ js, c.honest s h = true → vec h = T h) (hon : c.onDeg s.f m js vec = true) (j : ℕ) :
    c.atPosition s.f m js vec j = T j :=
  atPosition_true c hT ((positionSet_spec.1 hjs).1.filter _)
    (fun h hh => (positions_le c hr hjs).1 h (List.mem_of_mem_filter hh)) (honest_many c hr hjs hl)
    (fun _ hh => List.mem_of_mem_filter hh) (fun h hh => hv h (List.mem_filter.1 hh).1 (List.mem_filter.1 hh).2) hon j

theorem atZero_honest (c : Ctx K A P) {s : Sid P A} (hr : c.committeeOk s.committee = true) {js : List ℕ} {m : ℕ}
    {vec T : ℕ → List A} (hT : PolyList K s.f T) (hjs : positionSet s.n js = true) (hl : 2 * s.f + 1 ≤ js.length)
    (hv : ∀ h ∈ js, c.honest s h = true → vec h = T h) (hon : c.onDeg s.f m js vec = true) :
    c.atZero s.f m js vec = T 0 :=
  atPosition_honest c hr hT hjs hl hv hon 0

theorem king_true (c : Ctx K A P) (F : Faults) {s : Sid P A} (hr : c.committeeOk s.committee = true) (pub : Pub P A)
    (st : Step) (hm : c.modeOn F s pub st ≠ .mul) (k : ℕ) {js : List ℕ} {m : ℕ} {vec : ℕ → List A}
    (hjs : positionSet s.n js = true) (hl : 2 * s.f + 1 ≤ js.length)
    (hv : ∀ h ∈ js, c.honest s h = true → vec h = kingVec s.f (c.stepVals F s pub st (c.truePt s h)) k)
    (hon : c.onDeg s.f m js vec = true) :
    c.atZero s.f m js vec = kingVec s.f (c.stepVals F s pub st (c.truePt s 0)) k :=
  atZero_honest c hr (trueVec_polyList c F s pub st hm k) hjs hl hv hon

theorem show_true (c : Ctx K A P) (F : Faults) {s : Sid P A} (hr : c.committeeOk s.committee = true) (pub : Pub P A)
    (st : Step) (hm : c.modeOn F s pub st ≠ .mul) {js : List ℕ} {m : ℕ} {vec : ℕ → List A}
    (hjs : positionSet s.n js = true) (hl : 2 * s.f + 1 ≤ js.length)
    (hv : ∀ h ∈ js, c.honest s h = true → vec h = c.stepVals F s pub st (c.truePt s h))
    (hon : c.onDeg s.f m js vec = true) : c.atZero s.f m js vec = c.stepVals F s pub st (c.truePt s 0) :=
  atZero_honest c hr (stepVals_polyList c F s pub st hm fun i H v => truePt_isPoly c s i H v) hjs hl hv hon

theorem ends_true (c : Ctx K A P) (F : Faults) {s : Sid P A} (hr : c.committeeOk s.committee = true) (pub : Pub P A)
    (st : Step) (run j : ℕ) (pf : Proof P A) {js : List ℕ} {m : ℕ} {vec : ℕ → List A}
    (hjs : positionSet s.n js = true) (hl : 2 * s.f + 1 ≤ js.length)
    (hv : ∀ h ∈ js, c.honest s h = true → vec h = c.endsOn F s pub st run j pf (c.truePt s h))
    (hon : c.onDeg s.f m js vec = true) : c.atPosition s.f m js vec j = c.endsOn F s pub st run j pf (c.truePt s j) :=
  atPosition_honest c hr (ends_polyList c F s pub st run j pf) hjs hl hv hon j

theorem take_true (c : Ctx K A P) (F : Faults) {s : Sid P A} (hr : c.committeeOk s.committee = true) (pub : Pub P A)
    (st : Step) (dg : Digest P A) {js G : List ℕ} {vec : ℕ → List A} (hjs : positionSet s.n js = true)
    (hG : G.Sublist js) (hl : 2 * s.f < G.length) (hv : ∀ h ∈ G, vec h = [c.chkOn F s pub st h dg (c.truePt s h)])
    (hon : c.onDeg (2 * s.f) 1 js vec = true) :
    c.atZero (2 * s.f) 1 js vec = [weighted (c.digestW dg) (c.stepVals F s pub st (c.truePt s 0))] := by
  have hT : PolyList K (2 * s.f) fun h => [c.chkOn F s pub st h dg (c.truePt s h)] :=
    polyList_ofMap [()] fun _ _ => (chk_isPoly c F s pub st dg).mono (by omega)
  rw [← chk_zero]
  exact atPosition_true c hT ((positionSet_spec.1 hjs).1.sublist hG) (fun h hh => (positions_le c hr hjs).1 h (hG.subset hh)) hl
    (fun h hh => hG.subset hh) hv hon 0

theorem mulKing_true (c : Ctx K A P) (F : Faults) {s : Sid P A} (hr : c.committeeOk s.committee = true) (pub : Pub P A)
    (st : Step) (k : ℕ) {js : List ℕ} {m : ℕ} {vec : ℕ → List A} (hjs : positionSet s.n js = true)
    (hl : 2 * s.f + 1 ≤ js.length) (hv : ∀ h ∈ js, vec h = c.mulVals F s pub st h k (c.truePt s h))
    (hm : ∀ h ∈ js, (vec h).length = m + 1) :
    ((List.range m).map fun g => c.I.interp js (fun h => (vec h).getD g 0) 0) =
      kingVec s.f (c.stepVals F s pub st (c.truePt s 0)) k := by
  have hT := mulCols_polyList c F s pub st k
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 ∈ js := List.exists_mem_of_length_pos (by omega)
  have hlen : ∀ h, ((c.colsOn F s pub st h (c.truePt s h)).map fun col => evalCol col k).length = m := by
    intro h
    have e := hm h0 hh0
    rw [hv h0 hh0, Ctx.mulVals, Ctx.vecFor, List.length_append, List.length_singleton] at e
    rw [polyList_length hT h h0]
    exact Nat.succ.inj e
  rw [← mulVals_zero]
  apply List.ext_getElem (by simp only [List.length_map, List.length_range]; exact (hlen 0).symm.trans (by simp))
  intro g h1 h2
  have hg : g < m := by simpa using h1
  rw [List.getElem_map, List.getElem_range, interp_congr c.I (v' := fun h =>
      ((c.colsOn F s pub st h (c.truePt s h)).map fun col => evalCol col k).getD g 0) fun h hh => by
    rw [hv h hh, Ctx.mulVals, Ctx.vecFor, List.getD_append _ _ _ _ ((hlen h).symm ▸ hg)],
    interp_of_isPoly c.I (positionSet_spec.1 hjs).1 (positions_le c hr hjs).1 (polyList_getD hT g) (by omega) 0]
  exact List.getD_eq_getElem _ _ h2

theorem opened_true (c : Ctx K A P) {s : Sid P A} (hr : c.committeeOk s.committee = true) {xs : List A} {js : List ℕ}
    {cols : List (List A)} (hjs : positionSet s.n js = true) (hl : 2 * s.f + 1 ≤ js.length)
    (hc : ∀ col ∈ cols, col.length = s.f + 1)
    (hv : ∀ k ∈ js, c.honest s k = true → cols.map (fun col => evalCol col k) = kingVec s.f xs k) :
    cols.flatten = padded s.f xs := by
  rw [cols_eq c.I ((positionSet_spec.1 hjs).1.filter _)
    (fun k hk => (positions_le c hr hjs).1 k (List.mem_of_mem_filter hk)) (honest_many c hr hjs hl)
    (positions_le c hr hjs).2 hc fun k hk => hv k (List.mem_filter.1 hk).1 (List.mem_filter.1 hk).2]
  rfl

end Opening

end Gyre.Async
