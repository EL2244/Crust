import Honest.SView
import Honest.PTrue
import Honest.SForm
import Honest.FBatA
/-! Streams from free run keys, and the run of the engine without corrupt places. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO E2E.Hon Fields MM Spec Hon Classical
noncomputable section
variable {o : Ops} {R : Par} {rid : Y} {z : Bytes} {k : Place → Place → Bytes} {i : Place}
def gvCalls (R : Par) (z : Bytes) (k : Place → Place → Bytes) (i : Place) : List (Bytes × Lab × Place × Place) :=
  ((partners R i).map fun j => (j, k i j)).flatMap (fun x => (laneLabels.flatMap fun l => [(x.2, l, i, x.1), (x.2, l, x.1, i)]) ++
      padLabels.map fun l => (x.2, l, lo i x.1, hi i x.1)) ++
    if i ∈ R.S then (R.S.filter (· ≠ i)).map fun j => (z, .late, lo i j, hi i j) else []
theorem gv_mem {c : Bytes × Lab × Place × Place} : c ∈ gvCalls R z k i ↔
    (∃ j ∈ partners R i, c.1 = k i j ∧ c.2 ∈ SR.lanesL i j) ∨ (i ∈ R.S ∧ ∃ j ∈ R.S, j ≠ i ∧ c = (z, .late, lo i j, hi i j)) := by
  unfold gvCalls SR.lanesL
  rw [List.mem_append, List.flatMap_map, List.mem_flatMap]
  refine or_congr (exists_congr fun j => and_congr_right fun _ => ?_) ?_
  · obtain ⟨k, x⟩ := c
    simp only [Function.comp, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨l, hl, ⟨e, e'⟩ | ⟨e, e'⟩⟩ | ⟨l, hl, e, e'⟩)
      · exact ⟨e, .inl ⟨l, hl, .inl e'⟩⟩
      · exact ⟨e, .inl ⟨l, hl, .inr e'⟩⟩
      · exact ⟨e.symm, .inr ⟨l, hl, e'⟩⟩
    · rintro ⟨e, ⟨l, hl, e' | e'⟩ | ⟨l, hl, e'⟩⟩
      · exact .inl ⟨l, hl, .inl ⟨e, e'⟩⟩
      · exact .inl ⟨l, hl, .inr ⟨e, e'⟩⟩
      · exact .inr ⟨l, hl, e.symm, e'⟩
  · split
    · rename_i h
      rw [List.mem_map]
      constructor
      · rintro ⟨j, hj, e⟩
        exact ⟨h, j, (List.mem_filter.1 hj).1, by simpa using (List.mem_filter.1 hj).2, e.symm⟩
      · rintro ⟨_, j, hj, ne, e⟩
        exact ⟨j, List.mem_filter.2 ⟨hj, by simpa using ne⟩, e.symm⟩
    · rename_i h
      exact ⟨fun m => (nomatch m), fun m => absurd m.1 h⟩
theorem gv_key {l : Lab} {a b : Place} (c : Bytes × Lab × Place × Place) (hc : c ∈ gvCalls R z k i) (e : c.2 = (l, a, b)) :
    c.1 = if l = .late then z else k i (SR.otherL i (l, a, b)) := by
  rcases gv_mem.1 hc with ⟨j, hj, e1, m⟩ | ⟨_, j, _, ne, rfl⟩
  · rw [e] at m
    have nl : l ≠ .late := by
      rintro rfl
      rcases SR.mem_lanes.1 m with ⟨h, _⟩ | ⟨h, _⟩
      · exact SR.labelsL.2.2.2.1 h
      · exact SR.labelsL.2.2.2.2 h
    rw [SR.other_lanes (SR.partner_neL hj) m, e1, if_neg nl]
  · cases e
    rw [if_pos rfl]
theorem gv_used {l : Lab} {a b : Place} : (∃ c ∈ gvCalls R z k i, c.2 = (l, a, b)) ↔ SR.Used R i l a b := by
  unfold SR.Used
  constructor
  · rintro ⟨c, hc, e⟩
    rcases gv_mem.1 hc with ⟨j, hj, _, m⟩ | ⟨h, j, hj, ne, rfl⟩
    · rw [e] at m; exact .inl ⟨j, hj, SR.mem_lanes.1 m⟩
    · cases e; exact .inr ⟨rfl, h, j, hj, ne, rfl, rfl⟩
  · rintro (⟨j, hj, m⟩ | ⟨rfl, h, j, hj, ne, rfl, rfl⟩)
    · exact ⟨(_, l, a, b), gv_mem.2 (.inl ⟨j, hj, rfl, SR.mem_lanes.2 m⟩), rfl⟩
    · exact ⟨_, gv_mem.2 (.inr ⟨h, j, hj, ne, rfl⟩), rfl⟩
variable (o R rid z k) in
def gvOne (i : Place) (m : Bool) (l : Lab) (a b : Place) : Option Big :=
  ((gvCalls R z k i).find? fun c => decide (c.2 = (l, a, b))).map fun c => o.ro (.key c.1 (if l = .late then .late rid a b m else .strm l a b m))
variable (o R rid z k) in
def gvStrm (i : Place) : Strm := Spec.fetch o R i rid (fun _ => z) ((partners R i).map fun j => (j, k i j))
theorem gv_one (i : Place) (m : Bool) (l : Lab) (a b : Place) : gvOne o R rid z k i m l a b = if SR.Used R i l a b then
    some (o.ro (.key (if l = .late then z else k i (SR.otherL i (l, a, b))) (if l = .late then .late rid a b m else .strm l a b m))) else none := by
  unfold gvOne
  rw [find_key _ _ _ gv_key]
  by_cases h : SR.Used R i l a b
  · rw [if_pos h, if_pos (gv_used.2 h)]
  · rw [if_neg h, if_neg fun e => h (gv_used.1 e)]
theorem gv_p (i : Place) (l : Lab) (a b : Place) (n : Nat) : (gvStrm o R rid z k i).p l a b n =
    match gvOne o R rid z k i false l a b with | some x => if h : n < 2 ^ 22 then x.2.1 ⟨n, h⟩ else 0 | none => 0 := rfl
theorem gv_q (i : Place) (l : Lab) (a b : Place) (n : Nat) : (gvStrm o R rid z k i).q l a b n =
    match gvOne o R rid z k i true l a b with | some x => if h : n < 2 ^ 22 then x.2.2.1 ⟨n, h⟩ else 0 | none => 0 := rfl
theorem gv_symm {a : Place} (hi : i ∈ R.places) (ha : a ∈ R.places) (ne : a ≠ i) (e : k i a = k a i) (m : Bool) (l : Lab) :
    gvOne o R rid z k i m l a i = gvOne o R rid z k a m l a i := by
  rw [gv_one, gv_one, show SR.otherL i (l, a, i) = a by simp [SR.otherL, ne], show SR.otherL a (l, a, i) = i by simp [SR.otherL], e]
  by_cases h : SR.Used R i l a i
  · rw [if_pos h, if_pos (used_symm hi ha ne (.inr ⟨rfl, rfl⟩) h)]
  · rw [if_neg h, if_neg fun h' => h (used_symm ha hi (Ne.symm ne) (.inl ⟨rfl, rfl⟩) h')]
theorem gv_none {a b : Place} (hi : i ∈ R.places) (h : a = b ∨ a ∉ R.places) (m : Bool) (l : Lab) : gvOne o R rid z k i m l a b = none := by
  rw [gv_one, if_neg]
  intro u
  have := used_ends hi u
  exact h.elim this.1 fun n => n this.2.1
/-- The streams of a place are those of one run. -/
theorem gv_view (hi : i ∈ R.places) (e : ∀ a ∈ R.places, a ≠ i → k i a = k a i) {ω ω' : Om} (h1 : ω.1 = zeroOm.1) (h2 : ω.2.1 = zeroOm.2.1)
    (p : ∀ u l a b n, ω'.1 (u, l, a, b, n) = if a ∈ R.places then (gvStrm o R rid z k a).p l a b n else 0)
    (q : ∀ u l a b n, ω'.2.1 (u, l, a, b, n) = if a ∈ R.places then (gvStrm o R rid z k a).q l a b n else 0) (s : E2E.Vec) :
    (view (alone R i).C ω i ⟨fun _ => true, gvStrm o R rid z k i, s⟩).s = (vw ω' i).s := by
  unfold vw view
  simp only []
  congr 1
  · refine mix_eq hi _ _ _ _ _ _ (fun a => (gvStrm o R rid z k a).p) h1 rfl p (fun a l b c n hn => ?_) (fun l n => ?_)
      (fun l a n ha => ?_) fun l a n ha ne => ?_
    · rw [gv_p]; split
      · rw [dif_neg hn]
      · rfl
    · rw [gv_p, gv_none hi (.inl rfl)]
    · rw [gv_p, gv_none hi (.inr ha)]
    · rw [gv_p, gv_p, gv_symm hi ha ne (e a ha ne)]
  · refine mix_eq hi _ _ _ _ _ _ (fun a => (gvStrm o R rid z k a).q) h2 rfl q (fun a l b c n hn => ?_) (fun l n => ?_)
      (fun l a n ha => ?_) fun l a n ha ne => ?_
    · rw [gv_q]; split
      · rw [dif_neg hn]
      · rfl
    · rw [gv_q, gv_none hi (.inl rfl)]
    · rw [gv_q, gv_none hi (.inr ha)]
    · rw [gv_q, gv_q, gv_symm hi ha ne (e a ha ne)]

/-- The setting without corrupt places. -/
def gvAll (R : Par) : Par := { R with C := fun _ => false }
theorem gv_honest (ok : R.Ok) (kb : R.kind = .batch) : AllHonest (gvAll R) :=
  ⟨⟨ok.f_pos, ok.f_le, ok.S_sorted, ok.S_old, ok.S_len, Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_eq_nil_iff.2 fun _ _ => nofun))) (Nat.zero_le _),
    ok.K_ok, ok.N_nil, ok.P_ok,
    fun h => by rw [show (gvAll R).kind = _ from kb] at h; cases h⟩, fun _ => rfl⟩
theorem gv_send : (gvAll R).send = R.send := (SR.alone_send (R := gvAll R) (i := 0)).symm.trans (SR.alone_send (R := R) (i := 0))
theorem gv_test : (gvAll R).test = R.test := (SR.alone_test (R := gvAll R) (i := 0)).symm.trans (SR.alone_test (R := R) (i := 0))
theorem gv_opened : opened (gvAll R) = opened R := rfl
theorem gv_com : com (gvAll R) = com R := rfl
theorem gv_prv : prv (gvAll R) = prv R := rfl
theorem gv_sends : Sends (gvAll R) = Sends R := rfl
theorem gv_few : FewP (gvAll R) = FewP R := rfl
variable {A : Mat} {ω : Om} {key : Place → E2E.Vec} {sd : Side}
theorem gv_play : ∀ r, E2E.Hon.play (gvAll R) A ω key sd r = E2E.Hon.play R A ω key sd r
  | 0 => rfl
  | r + 1 => by rw [E2E.Hon.play, E2E.Hon.play, gv_play r, gv_send, gv_com, gv_prv, gv_sends]
theorem gv_three {cs cs' : List Common} {h h' : List Msgs} (a : h.getD 1 .nil = h'.getD 1 .nil) (b : h.headD .nil = h'.headD .nil) (u g : Nat) :
    opened R cs h 3 u g = opened R cs' h' 3 u g := by
  have d : deal h = deal h' := by unfold deal; rw [b]
  have m : R.task.maskNo (R.live cs) 3 u = R.task.maskNo (R.live cs') 3 u := by
    unfold Index.Task.maskNo; simp only [Nat.reduceEqDiff, false_and, if_false]
  unfold opened off
  rw [d, m, show h.getD (3 - 2) .nil = h'.getD (3 - 2) .nil from a]
attribute [local irreducible] opened E2E.Hon.play dealt0 in
theorem gv_tests (ok : R.Ok) (kb : R.kind = .batch) (w : R.WordP 0 (sd.wd 0) ∧ R.WordP 1 (sd.wd 1)) (h : ¬ FewP R ω.1) {r : Nat} (hr : r < 17) :
    R.test (E2E.Hon.play R A ω key sd r).cs ((E2E.Hon.play R A ω key sd (r + 1)).cs.getD r .nil) ∧ ∀ u g, u < R.task.R → g < R.kap →
      LK.NzSquare (opened R (E2E.Hon.play R A ω key sd 1).cs (E2E.Hon.play R A ω key sd 2).h 3 u g) := by
  have H : P.Hyp (gvAll R) sd := ⟨gv_honest ok kb, kb, w.1, w.2⟩
  rw [← gv_few] at h
  refine ⟨?_, fun u g hu hg => ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, j ∈ R.S := List.exists_mem_of_length_pos (by have := ok.S_len; omega)
    have st : R.stop j = 17 := by
      rcases stop_cases ok j with ⟨a, -⟩ | ⟨-, -, -, ⟨-, a⟩ | ⟨a, -⟩⟩ | ⟨a, -⟩
      · rw [kb] at a; cases a
      · exact a
      · exact absurd hj a
      · rw [kb] at a; cases a
    have t := ((trueP (gvAll R) A ω key sd H.hon kb w.1 w.2 h).1 r j (List.mem_append_left _ hj) (by rw [show (gvAll R).stop j = _ from st]; exact hr)).2.2
    rw [gv_play, gv_play, gv_test, tr_get _ _ _ _ _ (Nat.lt_succ_self r)] at t
    rw [cs_get _ _ _ _ _ (Nat.lt_succ_self r)]
    exact t
  · have s := P.sq_true (A := A) (ω := ω) (key := key) H (u := u) (g := g) hu hg
    have d := P.defs (R := gvAll R) (A := A) (ω := ω) (key := key) (sd := sd)
    have e : opened R (E2E.Hon.play R A ω key sd 1).cs (E2E.Hon.play R A ω key sd 2).h 3 u g = P.op (gvAll R) A ω key sd 3 u g := by
      unfold P.op
      rw [d.1, d.2.1, gv_play, gv_opened]
      exact gv_three ((fb_get _ _ _ _ _ (show 1 < 2 by decide)).trans (fb_get _ _ _ _ _ (show 1 < 17 by decide)).symm)
        ((fb_head _ _ _ _ _ 1).trans (fb_head _ _ _ _ _ 16).symm) u g
    rw [e, s]
    refine ⟨fun y => h (.inl ⟨u, g, hu, hg, ?_⟩), _, rfl⟩
    show dealt0 (gvAll R) ω.1 (Packed.Lay.isrc (gvAll R).task u) g = 0
    generalize dealt0 (gvAll R) ω.1 (Packed.Lay.isrc (gvAll R).task u) g = v at y
    grind
end
end Threshold.Moulin.Out.G
