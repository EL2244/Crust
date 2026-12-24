import Refine.ChainRelay.Proof.OkAsker
/-! Each step keeps the parts of the state fitting. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf} {s : State} {now : ℕ}

theorem ite_keeps {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {x y : α} (a : P x) (b : P y) :
    P (if c then x else y) := by split <;> assumption
theorem Ok.close (h : Ok C s) (w : ℕ) : Ok C (close C s now w) := by
  refine Ok.onWant (foldl_keeps (P := Ok C) (fun _ _ _ ht => ht.mark _ _) _ h) w fun x _ ⟨a, b, c, d, e, _, _⟩ => ?_
  split
  · exact ⟨a, b, c, d, e, by simp, by simp⟩
  · exact ⟨a, b, List.nodup_nil, d, e, by simp, by simp⟩
theorem Ok.park (h : Ok C s) (w : ℕ) : Ok C (park C s now w).2 := by
  unfold Spec.park
  split
  · exact h
  dsimp only
  split
  · exact h
  generalize (if (s.want w).given = [] then (s.want w).reach else 0) = handed
  refine Ok.onWant (Ok.close ?_ w) w fun _ _ => id
  split
  · exact h.onWant _ fun _ _ hx => by exact hx
  · exact h
theorem Ok.parkDue (h : Ok C s) : Ok C (parkDue C s now).2 :=
  foldl_keeps (P := fun r : List ℕ × State => Ok C r.2) (fun _ _ _ ht => ht.park _) _ h
theorem Ok.markLate (h : Ok C s) : Ok C (markLate C s now) := by
  have h1 : Ok C { s with peers := (Spec.markLate C s now).peers } := by
    refine h.withPeers (by simp [Spec.markLate]) fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hy
    split <;> exact h.each s.peers[i] (List.getElem_mem hi)
  refine h1.withWants fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a, b, c⟩ := h.wants y hy
  refine ⟨fun o ho => ?_, ?_, c⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ho
    split <;> exact a u hu
  · rw [List.map_map]
    convert b using 2
    funext o; simp only [Function.comp]; split <;> rfl
theorem Ok.pin (h : Ok C s) (subject : Bytes) (j : ℕ) : Ok C (pin C s now subject j) := by
  unfold Spec.pin
  split
  · split
    · exact h.onVote j _ (f := fun v => { v with pinned := after now C.keep }) fun _ => id
    · exact h
  · exact h
theorem Ok.claim (subject salt : Bytes) : ∀ (l : List ℕ) {t : State}, Ok C t → Ok C (claim C now subject salt l t).2.2
  | [], _, h => h
  | j :: l, _, h => Ok.claim subject salt l (h.pin subject j)
theorem Ok.ask (h : Ok C s) {x : Want} (hx : x.Ok C) (salt : Bytes) (k : ℕ) :
    Ok C (ask C s now salt x k).1 ∧ (ask C s now salt x k).2.Ok C := by
  obtain ⟨a, b, -, c⟩ := hx.onOffer k (f := fun y => { y with fresh := false, opened := some now, running := true })
    fun _ _ ho => ⟨ho, rfl⟩
  exact ⟨(((Ok.claim _ salt _ h).emit _).count _).onPeer _ fun _ => id, a, b, nodup_add hx.2.2.1 _, c⟩
theorem Ok.round (salt : Bytes) (width : ℕ) : ∀ (l : List ℕ) (count gap most : ℕ) (r : State × Want),
    Ok C r.1 ∧ r.2.Ok C → Ok C (round C now salt width l count gap most r).1 ∧
      (round C now salt width l count gap most r).2.Ok C
  | [], _, _, _, _, h => h
  | k :: l, _, _, _, (t, x), h => by
    unfold Spec.round; dsimp only
    split
    · exact h
    · exact Ok.round salt width l _ _ _ _ (h.1.ask h.2 salt k)
theorem Ok.giveAgain {r : State × Want} (h : Ok C r.1 ∧ r.2.Ok C) (a : ℕ × Bytes) :
    Ok C (giveAgain r a).1 ∧ (giveAgain r a).2.Ok C :=
  ⟨((h.1.mark _ _).count _).emit _,
    h.2.onOffer a.1 (f := fun o => { o with fresh := false }) fun _ _ ho => ⟨ho, rfl⟩⟩
theorem Want.Ok.rest {x : Want} (h : x.Ok C) : x.rest.Ok C := by
  unfold Want.rest; split
  · exact h
  · exact ⟨h.1, h.2.1, List.nodup_nil, h.2.2.2⟩
theorem Ok.setWant (h : Ok C s) (w : ℕ) {x : Want} (hx : x.Ok C) : Ok C { s with wants := s.wants.set w x } :=
  h.withWants (forall_set h.wants hx)
/-- The state and the slot with which a round begins. -/
def opening (C : Conf) (s : State) (now w : ℕ) : State × Want :=
  let s₁ := (close C s now w).stepped
  let old := s₁.want w
  ({ s₁ with wants := s₁.wants.set w { slot := old.slot } },
   { old with reach := max old.reach (old.parked.getD 0), parked := none, began := now })
/-- The two ways in which a round goes on after the second certificates are given. -/
theorem pursue_cases (C : Conf) (s : State) (now w : ℕ) : ∃ (again : List (ℕ × Bytes)) (r : State × Want),
    r = again.foldl giveAgain (opening C s now w) ∧
    ((∃ k m, pursue C s now w = deliver C (State.count
        { r.1 with wants := r.1.wants.set w (r.2.onOffer k fun o => { o with fresh := false }) }
        fun c => { c with rebuilt := plus c.rebuilt 1 }) now (r.2.offer k).peer m) ∨
     ∃ salt width order z, (z = r.2 ∨ z = r.2.rest) ∧ pursue C s now w =
        { (round C now salt width order 0 0 0 (r.1, z)).1 with
          wants := (round C now salt width order 0 0 0 (r.1, z)).1.wants.set w
            (round C now salt width order 0 0 0 (r.1, z)).2 }) := by
  refine ⟨(survey C (opening C s now w).1 (opening C s now w).2 (draw C (close C s now w).stepped).2).again, _, rfl, ?_⟩
  unfold pursue
  dsimp only
  split
  · exact .inl ⟨_, _, rfl⟩
  · refine .inr ⟨_, _, _, _, ?_, rfl⟩
    split
    · exact .inr rfl
    · exact .inl rfl
theorem Ok.pursue (f : C.Fits) (h : Ok C s) (w : ℕ) : Ok C (pursue C s now w) := by
  have h1 := (h.close (now := now) w).stepped
  have h2 : Ok C (opening C s now w).1 ∧ (opening C s now w).2.Ok C := ⟨h1.setWant w (Want.ok_new _), h1.want w⟩
  obtain ⟨again, r, hr, e⟩ := pursue_cases C s now w
  have h3 : Ok C r.1 ∧ r.2.Ok C :=
    hr ▸ foldl_keeps (P := fun r : State × Want => Ok C r.1 ∧ r.2.Ok C) (fun _ a _ ht => Ok.giveAgain ht a) _ h2
  rcases e with ⟨k, m, e⟩ | ⟨salt, width, order, z, hz, e⟩ <;> rw [e]
  · have := h3.2.offer_lt f k
    have hn := f.n
    exact ((h3.1.setWant w (h3.2.onOffer k (f := fun o => { o with fresh := false })
      fun _ _ ho => ⟨ho, rfl⟩)).count _).deliver (by omega) m
  · have h4 := Ok.round (now := now) salt width order 0 0 0 (r.1, z) ⟨h3.1, hz.elim (· ▸ h3.2) (· ▸ h3.2.rest)⟩
    exact h4.1.setWant w h4.2
/-- The offer that a half of a turn asks stands, is fresh and has no running ask. -/
theorem scan_first {last : Bool} {a w k : ℕ} (h : (scan s last).first = some (a, w, k)) :
    w < s.wants.length ∧ k < (s.want w).offers.length ∧ ((s.want w).offer k).fresh ∧ ¬((s.want w).offer k).running := by
  let Q : Found → Prop := fun t => ∀ a w k, t.first = some (a, w, k) →
    w < s.wants.length ∧ k < (s.want w).offers.length ∧ ((s.want w).offer k).fresh ∧ ¬((s.want w).offer k).running
  refine foldl_keeps (P := fun r : Found × Bool => Q r.1) (fun r v hv hr => ?_) _ (fun _ _ _ e => by cases e) a w k h
  have hv : v < s.wants.length := by simpa using hv
  unfold scanSlot
  refine ite_keeps (foldl_keeps (P := Q) (fun t j hj ht => ?_) _ hr) hr
  unfold scanOffer
  dsimp only
  split
  · exact ht
  rename_i c1
  split
  · exact ht
  rename_i c2
  split
  · exact ht
  unfold Found.meet
  refine ite_keeps (P := Q) (fun _ _ _ e => ?_) ht
  cases e
  exact ⟨hv, by simpa using hj, by simpa using (not_or.1 c1).1, (not_or.1 c2).1⟩
/-- An ask in a turn is a round with one offer. -/
theorem askInTurn_eq (last : Bool) (w k : ℕ) : askInTurn C s now last w k =
    let r := round C now (draw C s.stepped).1 1 [k] 0 0 0
      ({ s.stepped with wants := s.stepped.wants.set w { slot := (s.stepped.want w).slot } }, s.stepped.want w)
    State.onPeer { r.1 with wants := r.1.wants.set w { r.2 with
        reach := (s.stepped.want w).reach, asked := (s.stepped.want w).asked,
        due := some ((s.stepped.want w).due.getD (after now C.timeout)) } }
      ((s.stepped.want w).offer k).peer
      fun y => { y with turned := if last then (y.turned.1, s.stepped.step) else (s.stepped.step, y.turned.2) } := by
  simp [askInTurn, round]
/-- What an ask in a turn and the setting of the next turn keep, a turn keeps. -/
theorem takeTurn_keeps {P : State → Prop} (h : P s)
    (ha : ∀ t last w k, P t → w < t.wants.length → k < (t.want w).offers.length → ((t.want w).offer k).fresh →
      P (askInTurn C t now last w k)) (ht : ∀ t x g, P t → P { t with turn := x, goals := g }) : P (takeTurn C s now) := by
  have half : ∀ t last, P t → P (halfTurn C t now last) := fun t last h => by
    unfold halfTurn
    split
    · rename_i e; exact ha _ _ _ _ h (scan_first e).1 (scan_first e).2.1 (scan_first e).2.2.1
    · exact h
  exact ht _ _ _ (half _ _ (half _ _ h))
theorem Ok.askInTurn (h : Ok C s) (last : Bool) (w k : ℕ) : Ok C (askInTurn C s now last w k) := by
  have h1 := h.stepped
  have hx := h1.want w
  obtain ⟨a, b, c, -, d⟩ := (h1.setWant w (Want.ok_new (s.stepped.want w).slot)).ask (now := now) hx (draw C s.stepped).1 k
  refine Ok.onPeer (a.setWant w ?_) _ fun _ => id
  exact ⟨b, c, hx.2.2.1, d⟩
theorem Ok.takeTurn (h : Ok C s) : Ok C (takeTurn C s now) :=
  takeTurn_keeps h (fun _ last w k ht _ _ _ => ht.askInTurn last w k) fun _ _ _ ht => ht.of rfl rfl ht.wants ht.kept fun _ => id
/-- What each part of a search keeps, the search keeps. -/
theorem search_keeps {P : State → Prop} (h : P s) (hl : ∀ t, P t → P (markLate C t now))
    (hp : ∀ t w, P t → P (park C t now w).2) (hu : ∀ t w, P t → P (pursue C t now w))
    (ht : ∀ t, P t → P (takeTurn C t now)) (hr : ∀ t, P t → P (replay t))
    (he : ∀ t, P t → P (expire C t now)) : P (search C s now) := by
  have h1 : P (parkDue C (if due s now = [] then s else markLate C s now) now).2 :=
    foldl_keeps (P := fun r : List ℕ × State => P r.2) (fun _ _ _ ht => hp _ _ ht) _ (ite_keeps h (hl s h))
  unfold search
  generalize parkDue C _ now = r at h1
  obtain ⟨parked, s₁⟩ := r
  have h3 := foldl_keeps (P := P) (l := parked) (f := fun t w => if better C t now w = none then pursue C t now w else t)
    (fun t w _ ht => ite_keeps (hu t w ht) ht) _
    (foldl_keeps (P := P) (l := due s₁ now) (f := (pursue C · now)) (fun t w _ ht => hu t w ht) _ h1)
  exact he _ (ite_keeps (hr _ (ite_keeps (ht _ h3) h3)) (ite_keeps (ht _ h3) h3))
theorem Ok.search (f : C.Fits) (h : Ok C s) : Ok C (search C s now) :=
  search_keeps h (fun _ => Ok.markLate) (fun _ w ht => ht.park w) (fun _ w ht => ht.pursue f w) (fun _ => Ok.takeTurn)
    (fun _ => Ok.replay) fun _ => Ok.expire
theorem Ok.step (f : C.Fits) (h : Ok C s) {e : Event} (he : e.Small) : Ok C (step C s e) := by
  cases e with
  | broadcast now m => exact h.broadcast f he
  | vote now p m => exact h.vote f p he.2
  | receive now p m => exact h.receive f he.1 he.2
  | block now p b => exact h.block he b
  | unplayed now p m => exact h.unplayed p m
  | tick now => exact (h.search f).serve
  | counts => exact h.count fun _ => {}
/-- Offers of one slot come from distinct validators. -/
theorem Want.Ok.offers_le {x : Want} (h : x.Ok C) : x.offers.length ≤ C.n ∧ x.gave.length ≤ C.n ∧ x.given.length ≤ C.n := by
  have a := length_le_of_nodup h.2.1 (n := C.n) fun p hp => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
    exact (h.1 o ho).1
  have b := length_le_of_nodup h.2.2.2.1 h.2.2.2.2.1
  exact ⟨by simpa using a, b, h.2.2.2.2.2.2.trans b⟩

end Refine.ChainRelay.Spec
