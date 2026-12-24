import Refine.ChainRelay.Proof.SourcedAsker
/-! Rules 4 and 5 keep the grounds. -/
namespace Refine.ChainRelay.Spec.Src
variable {C : Conf} {G : Grounds} {s : State} {now : ℕ}

/-- A certificate that remembered votes rebuild may be delivered. -/
def Built (C : Conf) (G : Grounds) : Prop := ∀ t, From G t → ∀ o, G.offer o →
  ∀ m ∈ rebuild C o (o.shape.signers.filterMap (part t o.subject)), G.A (.deliver o.peer m)

theorem offer_peer (x : Want) (j k : ℕ) {f : Offer → Offer} (hf : ∀ o, (f o).peer = o.peer) :
    ((x.onOffer j f).offer k).peer = (x.offer k).peer := by
  simp only [Want.offer, Want.onOffer, List.getD_eq_getElem?_getD, List.getElem?_modify]
  cases x.offers[k]? with
  | none => rfl
  | some o => simp only [Option.map_eq_map, Option.map_some, Option.getD_some]; split <;> simp [hf]

namespace From
theorem close (h : From G s) (w : ℕ) : From G (close C s now w) := by
  refine (foldl (fun t g ht => ht.mark _ _) _ h).onWant w fun y hy => ?_
  split <;> exact hy
theorem park (h : From G s) (w : ℕ) : From G (park C s now w).2 := by
  unfold Spec.park
  split
  · exact h
  dsimp only
  split
  · exact h
  dsimp only
  refine onWant (close ?_ w) w fun _ hy => by exact hy
  generalize (if (s.want w).given = [] then (s.want w).reach else 0) = handed
  split
  · refine h.onWant _ fun _ hy => ?_
    exact hy
  · exact h
theorem parkDue (h : From G s) : From G (parkDue C s now).2 := by
  unfold Spec.parkDue
  have : ∀ (l : List ℕ) (r : List ℕ × State), From G r.2 → From G (l.foldl (fun (parked, t) w =>
      (if (Spec.park C t now w).1 then parked ++ [w] else parked, (Spec.park C t now w).2)) r).2 := by
    intro l
    induction l with
    | nil => exact fun _ hr => hr
    | cons w l ih => exact fun r hr => ih _ (hr.park w)
  exact this _ _ h
theorem markLate (h : From G s) : From G (markLate C s now) := by
  refine ⟨fun x hx => ?_, h.mapIdx fun p y hy => ?_, h.kept, h.actions⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    intro o ho
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ho
    split <;> exact h.wants y hy u hu
  · split <;> exact hy
theorem pin (h : From G s) (subject : Bytes) (j : ℕ) : From G (pin C s now subject j) := by
  unfold Spec.pin
  split
  · split
    · exact h.onPeer j fun y hy => by rw [cores_onVote]; exacts [hy, fun _ => rfl]
    · exact h
  · exact h
theorem claim (subject salt : Bytes) : ∀ (l : List ℕ) {t : State}, From G t → From G (claim C now subject salt l t).2.2
  | [], _, h => h
  | j :: l, _, h => claim subject salt l (h.pin subject j)
theorem ask (h : From G s) {x : Want} (hx : G.want x) (salt : Bytes) (k : ℕ) :
    From G (ask C s now salt x k).1 ∧ G.want (ask C s now salt x k).2 := by
  unfold Spec.ask
  dsimp only
  exact ⟨onPeer (count (emit (claim _ _ _ h) (G.send _ _)) _) _ fun _ hy => by exact hy,
    Grounds.onOffer hx fun _ ho => by exact ho⟩
theorem round (salt : Bytes) (width : ℕ) : ∀ (l : List ℕ) (count gap most : ℕ) (r : State × Want), From G r.1 →
    G.want r.2 → From G (round C now salt width l count gap most r).1 ∧
      G.want (round C now salt width l count gap most r).2
  | [], _, _, _, _, h, hx => ⟨h, hx⟩
  | k :: l, _, _, _, (t, x), h, hx => by
    unfold Spec.round
    dsimp only
    split
    · exact ⟨h, hx⟩
    · exact round salt width l _ _ _ _ (ask h hx salt k).1 (ask h hx salt k).2

/-- What a survey rebuilds may be delivered. -/
theorem survey (b : Built C G) (h : From G s) {x : Want} (hx : G.want x) (secret : ℕ) :
    ∀ a, a ∈ (survey C s x secret).again ∨ (survey C s x secret).rebuilt = some a →
      G.A (.deliver (x.offer a.1).peer a.2) := by
  unfold Spec.survey
  refine List.foldlRecOn (motive := fun v : Survey => ∀ a, a ∈ v.again ∨ v.rebuilt = some a →
    G.A (.deliver (x.offer a.1).peer a.2)) _ _ (by simp) fun v ih k hk => ?_
  split
  swap
  · exact ih
  unfold look
  dsimp only
  split
  · rename_i m hm
    have hm' : G.A (.deliver (x.offer k).peer m) := by
      split at hm
      · exact b s h _ (hx _ (offer_mem (List.mem_range.1 hk))) m hm
      · cases hm
    split
    · rintro a (ha | ha)
      · rcases List.mem_append.1 ha with ha | ha
        exacts [ih a (.inl ha), List.mem_singleton.1 ha ▸ hm']
      · exact ih a (.inr ha)
    · rintro a (ha | ha)
      · exact ih a (.inl ha)
      · cases ha; exact hm'
  · split <;> exact ih
theorem giveAgain {x : Want} : ∀ (l : List (ℕ × Bytes)) (r : State × Want), From G r.1 → G.want r.2 →
    (∀ k, (r.2.offer k).peer = (x.offer k).peer) → (∀ a ∈ l, G.A (.deliver (x.offer a.1).peer a.2)) →
    From G (l.foldl giveAgain r).1 ∧ G.want (l.foldl giveAgain r).2 ∧
      ∀ k, ((l.foldl giveAgain r).2.offer k).peer = (x.offer k).peer
  | [], _, h, hx, hp, _ => ⟨h, hx, hp⟩
  | a :: l, r, h, hx, hp, ha => by
    refine giveAgain l (Spec.giveAgain r a) ?_ (Grounds.onOffer hx fun _ ho => by exact ho) (fun k => ?_)
      fun c hc => ha c (List.mem_cons_of_mem _ hc)
    · exact emit (count (h.mark _ _) _) (by rw [hp]; exact ha a List.mem_cons_self)
    · rw [← hp k]; exact offer_peer _ _ _ fun _ => rfl
theorem pursue (b : Built C G) (h : From G s) (w : ℕ) : From G (pursue C s now w) := by
  have key : ∀ (t : State) (x : Want) (salt : Bytes) (v : Survey) (r : State × Want), From G t → G.want x →
      (∀ a, a ∈ v.again ∨ v.rebuilt = some a → G.A (.deliver (x.offer a.1).peer a.2)) →
      r = v.again.foldl Spec.giveAgain (t, x) →
      (∀ k m, v.rebuilt = some (k, m) → From G (Spec.deliver C (State.count
        { r.1 with wants := r.1.wants.set w (r.2.onOffer k fun o => { o with fresh := false }) }
        fun c => { c with rebuilt := plus c.rebuilt 1 }) now (r.2.offer k).peer m)) ∧
      ∀ z width order, z = (if v.order = [] then r.2.rest else r.2) →
        From G { (Spec.round C now salt width order 0 0 0 (r.1, z)).1 with
          wants := (Spec.round C now salt width order 0 0 0 (r.1, z)).1.wants.set w
            (Spec.round C now salt width order 0 0 0 (r.1, z)).2 } := by
    intro t x salt v r ht hx hv e
    have h3 := giveAgain (x := x) v.again (t, x) ht hx (fun _ => rfl) fun a ha => hv a (.inl ha)
    rw [← e] at h3
    refine ⟨fun k m hr => ?_, fun z width order hz => ?_⟩
    · refine deliver (count (h3.1.setWant w (Grounds.onOffer h3.2.1 fun _ ho => by exact ho)) _) ?_
      rw [h3.2.2]; exact hv (k, m) (.inr hr)
    · have hz : G.want z := by
        rw [hz]; unfold Want.rest
        split
        · split <;> exact h3.2.1
        · exact h3.2.1
      have h4 := round (C := C) (now := now) salt width order 0 0 0 (r.1, z) h3.1 hz
      exact h4.1.setWant w h4.2
  have h1 := (h.close (C := C) (now := now) w).stepped
  have h2 := h1.setWant w (x := { slot := ((Spec.close C s now w).stepped.want w).slot }) fun o ho => by cases ho
  unfold Spec.pursue
  dsimp only
  split
  · rename_i k m hr
    exact (key _ _ [] _ _ h2 (by exact h1.want w) (h2.survey b (by exact h1.want w) _) rfl).1 k m hr
  · exact (key _ _ _ _ _ h2 (by exact h1.want w) (h2.survey b (by exact h1.want w) _) rfl).2 _ _ _ rfl
theorem halfTurn (h : From G s) (last : Bool) : From G (halfTurn C s now last) := by
  unfold Spec.halfTurn
  split
  swap
  · exact h
  rename_i w k _
  have h1 := h.stepped
  have h2 := (h1.setWant w (x := { slot := (s.stepped.want w).slot }) fun o ho => by cases ho).ask (C := C) (now := now)
    (h1.want w) (draw C s.stepped).1 k
  exact onPeer (h2.1.setWant w (by exact h2.2)) _ fun _ hy => hy
theorem takeTurn (h : From G s) : From G (takeTurn C s now) :=
  have h1 := (h.halfTurn (C := C) (now := now) false).halfTurn (C := C) (now := now) true
  ⟨h1.wants, h1.peers, h1.kept, h1.actions⟩
theorem tick (b : Built C G) (h : From G s) : From G (tick C s now) := by
  unfold Spec.tick search
  have h0 : From G (if due s now = [] then s else Spec.markLate C s now) := by
    split
    exacts [h, h.markLate]
  have h1 := h0.parkDue (C := C) (now := now)
  split
  rename_i parked s₁ e
  rw [e] at h1
  extract_lets s₂ s₃ s₄
  have h2 : From G s₂ := foldl (fun t w ht => ht.pursue b w) _ h1
  have h3 : From G s₃ := foldl (fun t w ht => by
    split
    exacts [ht.pursue b w, ht]) _ h2
  have h4 : From G s₄ := by
    unfold s₄
    split
    exacts [h3.takeTurn, h3]
  refine serve (expire ?_)
  split
  exacts [h4.replay, h4]
end From

end Refine.ChainRelay.Spec.Src
