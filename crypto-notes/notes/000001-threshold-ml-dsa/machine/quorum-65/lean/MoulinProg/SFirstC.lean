import MoulinProg.SFirstB
import Model.SR.LocalB
/-! The reply to round 1 in the specification. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Classical
variable {o : Ops} {R : Par} {i : Place}

theorem find_key {α β : Type} [DecidableEq β] {l : List (α × β)} {k : α} {t : β} (h : (k, t) ∈ l) (u : ∀ c ∈ l, c.2 = t → c.1 = k) :
    (l.find? fun c => c.2 = t) = some (k, t) := by
  cases e : l.find? fun c => decide (c.2 = t) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 e _ h)
  | some c =>
    have a := of_decide_eq_true (List.find?_some (p := fun c : α × β => decide (c.2 = t)) e)
    rw [← u c (List.mem_of_find?_eq_some e) a, ← a]
def peerOf (i a b : Place) : Place := if a = i then b else a
theorem other_l (i j : Place) : peerOf i i j = j := if_pos rfl
theorem other_r {i j : Place} (h : j ≠ i) : peerOf i j i = j := if_neg h
theorem other_lohi {i j : Place} (h : j ≠ i) : peerOf i (lo i j) (hi i j) = j := by
  rcases E2E.SR.lohiL i j with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  · exact other_l ..
  · exact other_r h
theorem partner_ne {j : Place} (h : j ∈ partners R i) : j ≠ i := by simpa using (List.mem_filter.1 h).2
/-- The calls of fetch. -/
def callsOf (R : Par) (i : Place) (pk rk : Place → Bytes) : List (Bytes × E2E.Lab × Place × Place) :=
  ((partners R i).map fun j => (j, rk j)).flatMap (fun x => (laneLabels.flatMap fun l => [(x.2, l, i, x.1), (x.2, l, x.1, i)]) ++
      padLabels.map fun l => (x.2, l, lo i x.1, hi i x.1)) ++
    if i ∈ R.S then (R.S.filter (· ≠ i)).map fun j => (pk j, .late, lo i j, hi i j) else []
theorem calls_key {pk rk : Place → Bytes} {c : Bytes × E2E.Lab × Place × Place} (h : c ∈ callsOf R i pk rk) :
    c.1 = if c.2.1 = .late then pk (peerOf i c.2.2.1 c.2.2.2) else rk (peerOf i c.2.2.1 c.2.2.2) := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have ne := partner_ne hj
    rcases List.mem_append.1 h with h | h
    · obtain ⟨l, hl, h⟩ := List.mem_flatMap.1 h
      have nl := E2E.SR.labels'.2.2.2.1 l hl
      rcases List.mem_cons.1 h with rfl | h
      · rw [if_neg nl, other_l]
      · rw [List.mem_singleton.1 h, if_neg nl, other_r ne]
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
      rw [if_neg (E2E.SR.labels'.2.2.2.2 l hl), other_lohi ne]
  · split at h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      rw [if_pos rfl, other_lohi (by simpa using (List.mem_filter.1 hj).2)]
    · cases h
theorem fetch_at {pk rk : Place → Bytes} {rid : Y} {k : Bytes} {l : E2E.Lab} {a b : Place} (h : (k, l, a, b) ∈ callsOf R i pk rk) (n : Nat) :
    (fetch o R i rid pk ((partners R i).map fun j => (j, rk j))).p l a b n = valP o k (if l = .late then .late rid a b false else .strm l a b false) n ∧
    (fetch o R i rid pk ((partners R i).map fun j => (j, rk j))).q l a b n = valQ o k (if l = .late then .late rid a b true else .strm l a b true) n := by
  have e : (callsOf R i pk rk).find? (fun c => c.2 = (l, a, b)) = some (k, l, a, b) :=
    find_key h fun c hc e => by rw [calls_key hc, e]; exact (calls_key h).symm
  unfold callsOf at e
  unfold Spec.fetch valP valQ
  simp only [e, Option.map_some, and_self]
theorem view_pair {j : Place} (ne : j ≠ i) (ω : Om) (J : Join) (l : E2E.Lab) :
    (view (alone R i).C ω i J).s.p l (lo i j) (hi i j) = J.known.p l (lo i j) (hi i j) ∧
    (view (alone R i).C ω i J).s.q l (lo i j) (hi i j) = J.known.q l (lo i j) (hi i j) := by
  rcases E2E.SR.lohiL i j with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> constructor <;> funext n <;> simp [view, mix, alone, ne]
theorem keys_fetch {pk rk : Place → Bytes} {rid : Y} {ω : Om} {key : E2E.Vec} {hd ks : Vec} (hk : ks.size = 75048 ∧ Bnd ks 256)
    (hr : Has hd 480 (bytesOf rid)) (h1 : ∀ j ∈ partners R i, rkAt ks j = rk j) (h2 : ∀ j ∈ R.S, j ≠ i → pkAt ks j = pk j)
    (h3 : R.kind ≠ .keygen → i ∈ R.S → key.Len (2944, 1280) ∧ W8 ks 46376 2944 key.sec.p ∧ W4 ks 69928 1280 key.sec.q) :
    Keys o R i rid (view (alone R i).C ω i ⟨fun _ => true, fetch o R i rid pk ((partners R i).map fun j => (j, rk j)), key⟩).s key hd ks := by
  have v := E2E.SR.view_alone (R := R) (i := i) ω ⟨fun _ => true, fetch o R i rid pk ((partners R i).map fun j => (j, rk j)), key⟩
  have m : ∀ j ∈ partners R i, ∀ c, c ∈ (laneLabels.flatMap fun l => [(rk j, l, i, j), (rk j, l, j, i)]) ++
      padLabels.map (fun l => (rk j, l, lo i j, hi i j)) → c ∈ callsOf R i pk rk := fun j hj c hc =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨(j, rk j), List.mem_map.2 ⟨j, hj, rfl⟩, hc⟩)
  refine ⟨hk.1, hk.2, hr, fun j hj l hl n => ?_, fun j hj l hl n => ?_, fun hi j hj ne n => ?_, h3⟩
  · have nl := E2E.SR.labels'.2.2.2.1 l hl
    have a := fetch_at (o := o) (rid := rid) (m j hj (rk j, l, i, j) (List.mem_append_left _ (List.mem_flatMap.2 ⟨l, hl, by simp⟩))) n
    have b := fetch_at (o := o) (rid := rid) (m j hj (rk j, l, j, i) (List.mem_append_left _ (List.mem_flatMap.2 ⟨l, hl, by simp⟩))) n
    have x := v l i j (.inl ⟨j, hj, .inl ⟨hl, .inl ⟨rfl, rfl⟩⟩⟩)
    have y := v l j i (.inl ⟨j, hj, .inl ⟨hl, .inr ⟨rfl, rfl⟩⟩⟩)
    rw [if_neg nl, if_neg nl] at a b
    rw [x.1, x.2, y.1, y.2, h1 j hj]
    exact ⟨a.1, b.1, a.2, b.2⟩
  · have nl := E2E.SR.labels'.2.2.2.2 l hl
    have a := fetch_at (o := o) (rid := rid) (m j hj (rk j, l, lo i j, hi i j) (List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩))) n
    have x := v l _ _ (.inl ⟨j, hj, .inr ⟨hl, rfl, rfl⟩⟩)
    rw [if_neg nl, if_neg nl] at a
    rw [x.1, x.2, h1 j hj]
    exact a
  · have a := fetch_at (o := o) (rid := rid) (show (pk j, E2E.Lab.late, lo i j, RO.hi i j) ∈ callsOf R i pk rk from List.mem_append_right _ (by
      rw [if_pos hi]; exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨hj, by simpa using ne⟩, rfl⟩)) n
    have x := view_pair (R := R) ne ω ⟨fun _ => true, fetch o R i rid pk ((partners R i).map fun j => (j, rk j)), key⟩ .late
    rw [if_pos rfl, if_pos rfl] at a
    rw [x.1, x.2, h2 j hj ne]
    exact a

theorem stop_gt (R : Par) (i : Place) : 0 < R.stop i := by
  unfold Par.stop
  split
  · split <;> decide
  · split <;> omega
theorem joined (me : i ∈ R.places) (ω : Om) (J : Join) : let r := (alone R i).step ω .init (.join i J)
    r.1 = .msg (R.send (view (alone R i).C ω i J) J.key i []) ∧ r.2.tr i = [] ∧ r.2.join i = some J ∧ r.2.dead i = false := by
  have p := stop_gt R i
  have c : i ∈ (alone R i).places ∧ (alone R i).C i = false ∧ (RunSt.init.join i).isNone = true := ⟨me, by simp [alone], rfl⟩
  have d : ¬ (([] : List Reply).length = (alone R i).stop i ∧ (alone R i).keeps i) := fun h => by
    have := h.1; rw [E2E.SR.alone_stop] at this; simp at this; omega
  simp only [Par.step, if_pos c, Par.emit, if_neg d, E2E.SR.alone_send]
  simp [E2E.upd, RunSt.init]
theorem map_idx {α β : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (f : Nat → β) : l.map (fun j => f (l.idxOf j)) = tab l.length f := by
  apply List.ext_getElem (by simp [tab])
  intro k h1 h2
  simp only [List.getElem_map, tab, List.getElem_range]
  rw [h.idxOf_getElem]
/-- A value found by its place. -/
theorem find_place {α : Type} {l : List (Place × α)} (nd : (l.map (·.1)).Nodup) {x : Place × α} (h : x ∈ l) {β : Type} (g : Place × α → β) :
    ((l.map fun x => (x.1, g x)).find? fun y => y.1 = x.1) = some (x.1, g x) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.map_cons, List.find?_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : a.1 ≠ x.1 := fun e => nd.1 (e ▸ List.mem_map.2 ⟨x, h, rfl⟩)
      simp only [this, decide_false]
      exact ih nd.2 h
theorem find_none {α β : Type} {l : List (Place × α)} {j : Place} (h : j ∉ l.map (·.1)) (g : Place × α → β) :
    ((l.map fun x => (x.1, g x)).find? fun y => y.1 = j) = none :=
  List.find?_eq_none.2 fun y hy e => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h (List.mem_map.2 ⟨x, hx, of_decide_eq_true e⟩)
end Threshold.JPf
