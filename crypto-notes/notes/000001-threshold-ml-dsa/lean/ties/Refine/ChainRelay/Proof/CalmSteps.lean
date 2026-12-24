import Refine.ChainRelay.Proof.Calm
/-! The steps of rules 2, 3, 8, 9 and 10 are quiet, but for the fresh offer that an announcement brings. -/
namespace Refine.ChainRelay.Spec.Tally
variable {C : Conf} (s : State) {now : ℕ}

theorem quiet_reach (v : ℕ) : Quiet s (reach C s now v) := by
  unfold reach; split_ifs
  · exact .refl s
  all_goals exact .of rfl rfl rfl (fun _ h => h) (.refl _) (.refl _)
theorem quiet_replay : Quiet s (replay s) := by
  have h : ∀ x ∈ s.peers.zipIdx.flatMap fun (p, i) =>
      if p.blocked then [] else (p.votes.filter (owes s)).map fun v => Action.replay i v.message,
      ∃ i m, x = .replay i m := by
    simp only [List.mem_flatMap]
    rintro x ⟨⟨p, i⟩, -, h⟩
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h; exact ⟨_, _, rfl⟩
  refine ⟨.of rfl (fun x hx => by obtain ⟨i, m, rfl⟩ := h x hx; rfl) ?_ rfl (fun _ h => h) (.refl _), fun p => ?_, fun _ h => h,
    fun _ _ ha _ => (List.mem_append.1 ha).imp id fun c => by obtain ⟨i, m, e⟩ := h _ c; cases e⟩
  · simp only [replay, List.map_map]
    exact List.map_congr_left fun y _ => by simp only [Function.comp]; split <;> rfl
  · simp only [pot, asks, replay, List.countP_append]
    rw [(List.countP_eq_zero (l := List.flatMap _ _)).2 fun x hx => by
      obtain ⟨i, m, rfl⟩ := h x hx; simp [Action.sendsTo]]; simp
theorem quiet_unplayed (p : ℕ) (m : Bytes) : Quiet s (unplayed s now p m) := by
  unfold unplayed; split
  · exact .refl s
  · rename_i k _
    exact (Quiet.onPeer s p (f := (·.onVote k fun v => { v with early := true })) fun _ => rfl).trans
      (.of rfl rfl rfl (fun _ h => h) (.refl _) (.refl _))
theorem quiet_thank (x : Slot) (m : Bytes) : Quiet s (thank C s x m) := by
  unfold thank; split
  · exact .mark ..
  · exact .refl s
theorem quiet_markHeld (x : Slot) : Quiet s (markHeld s x) := by
  unfold markHeld
  split_ifs <;> exact .of rfl (by simp only [List.map_map]; rfl) rfl (fun _ h => h) (.refl _)
    (.sublist List.filter_sublist)
theorem unexpired_sub (l : List Kept) : unexpired C now l ⊆ l := by
  induction l with
  | nil => simp [unexpired]
  | cons k l ih => unfold unexpired; split; exacts [List.subset_cons_of_subset _ ih, fun _ h => h]
theorem quiet_expire : Quiet s (expire C s now) := .of rfl rfl rfl (unexpired_sub _) (.refl _) (.refl _)
theorem quiet_readVote (p : ℕ) (m : Bytes) : Quiet s (readVote C s now p m) := by
  unfold readVote; split
  · exact .refl s
  · rename_i x signer i _
    have h : Quiet s (if C.me = some p then reach C s now x.slot.view else s) := by
      split; exacts [quiet_reach .., .refl s]
    split
    · exact .refl s
    · dsimp only
      generalize (if C.me = some p then reach C s now x.slot.view else s) = s₁ at h
      split
      · exact h
      · split
        · exact h
        · exact h.trans (.onPeer _ _ fun _ => rfl)
theorem quiet_vote (p : ℕ) (m : Bytes) : Quiet s (vote C s now p m) :=
  Quiet.trans (t := heardOf C s now p)
    (ite_keeps (P := Quiet s) (.onPeer s p (f := fun y => { y with heard := after now C.timeout }) fun _ => rfl) (.refl s))
    (quiet_readVote ..)
theorem quiet_heed (p : ℕ) : Quiet s (heed C s now p) := by
  unfold heed; extract_lets s₁
  have h : Quiet s s₁ := .of rfl rfl rfl (fun _ h => h) (.refl _) (.refl _)
  split
  · exact (h.trans (.onPeer _ p (f := fun y => { y with heard := after now C.timeout }) fun _ => rfl)).trans (.deliver ..)
  · exact h
/-- Rules 11 and 12 touch neither the store of certificates nor the queue, the cycles or the pace. -/
theorem heed_same (p : ℕ) : (heed C s now p).kept = s.kept ∧ (heed C s now p).waiting = s.waiting ∧
    (heed C s now p).cycle = s.cycle ∧ (heed C s now p).outer = s.outer ∧ (heed C s now p).freeAt = s.freeAt := by
  unfold heed; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem quiet_deliver (p : ℕ) (m : Bytes) : Quiet s (deliver C s now p m) := by
  unfold deliver
  refine ((Quiet.admit s p).trans ?_).trans (.deliver ..)
  split
  · exact .refl _
  · split
    · exact .mark ..
    · exact .onWant _ _ fun x => .refl x
theorem quiet_block (p : ℕ) (b : Bool) : Quiet s (block C s now p b) := by
  unfold block; extract_lets s₁ s₂ s₃
  have h : Quiet s s₁ := (Quiet.admit s p).trans (.onPeer _ _ fun _ => rfl)
  have h₂ : Quiet s₁ s₂ := .onPeer _ _ fun _ => rfl
  have h₃ : Quiet s₂ s₃ := (Quiet.fewer List.filter_sublist).trans (.drained _)
  split
  · exact h
  · exact ((h.trans h₂).trans h₃).trans (.of rfl rfl rfl (fun _ h => h) (.refl _) (.map (fun x => by
      unfold Want.blocked; dsimp only; split <;> exact .refl x) _))
theorem quiet_withdraw (p : ℕ) (x : Slot) : Quiet s (withdraw s p x) := by
  have h : Quiet s (s.onPeer p fun y => { y with announced := y.announced.filter (· ≠ x) }) := .onPeer _ _ fun _ => rfl
  unfold withdraw; dsimp only; split
  · exact h
  · rename_i w hw
    split
    · refine Quiet.trans ?_ (.foldl (fun t (g : ℕ × ℕ) => .mark t g.1 _) _ _)
      exact h.trans (.of rfl rfl rfl (fun _ h => h) (.refl _) (.sublist (List.eraseIdx_sublist ..)))
    · refine h.trans (.of rfl rfl rfl (fun _ h => h) (.refl _) (.modify _ _ fun y hy => ?_))
      have e : s.want w = y := by simp [State.want, List.getD_eq_getElem?_getD, show s.wants[w]? = some y from hy]
      rw [e]
      exact ⟨fun _ => List.filter_sublist.countP_le, (List.filter_sublist.map _).subset⟩
theorem quiet_trim (p : ℕ) : Quiet s (trim C s p) := .foldl (fun s x => quiet_withdraw s p x) _ s
theorem quiet_failed (p : ℕ) (d : Bytes) : Quiet s (failed s now p d) := by
  unfold failed; split
  · exact .refl s
  · rename_i w k _
    have h : Quiet s (s.onWant w (·.onOffer k fun o => { o with opened := none, running := false })) :=
      .onWant _ _ fun x => thin_onOffer x k fun _ => ⟨rfl, rfl, rfl, id⟩
    dsimp only; split
    · exact h
    · split
      · exact (h.trans (.mark ..)).trans (.onWant _ _ fun x => .refl x)
      · exact h.trans (.mark ..)
theorem quiet_filled (p : ℕ) (d sent : Bytes) : Quiet s (filled C s now p d sent).2 := by
  unfold filled; split
  · exact .refl s
  · dsimp only; split
    · exact quiet_failed ..
    · split
      · exact quiet_failed ..
      · split
        · exact quiet_failed ..
        · refine Quiet.trans ?_ (quiet_deliver ..)
          refine Quiet.trans ?_ (.count ..)
          exact .onWant _ _ fun x => thin_onOffer x _ fun _ => ⟨rfl, rfl, rfl, id⟩

theorem freshIn_hear (q : ℕ) (x : Want) (o : Offer) (d : ℕ) :
    freshIn q (x.hear o d) ≤ freshIn q x + if q = o.peer then 1 else 0 := by
  unfold Want.hear; dsimp only; split
  · rename_i k hk
    show (x.offers.modify k _).countP _ ≤ x.offers.countP _ + _
    generalize x.offers = l at hk
    induction l generalizing k with
    | nil => simp
    | cons y l ih =>
      rw [List.findIdx?_cons] at hk
      split at hk
      · cases hk
        rename_i e
        have e : y.peer = o.peer := by simpa using e
        simp only [List.modify_zero_cons, List.countP_cons]
        by_cases c : q = o.peer
        · simp only [c, if_true]; split_ifs <;> omega
        · have c' : ¬o.peer = q := fun h => c h.symm
          split_ifs <;> simp_all
      · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hk
        have := ih j hj
        simp only [List.modify_succ_cons, List.countP_cons]; omega
  · simp only [freshIn, List.countP_append, List.countP_singleton]
    split_ifs <;> simp_all
theorem cards_hear (x : Want) (o : Offer) (d : ℕ) : cardsOf (x.hear o d) ⊆ (x.slot, o.peer, o.digest, o.shape) :: cardsOf x := by
  unfold Want.hear; dsimp only; split
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    rcases mem_modify hy with hy | ⟨z, hz, rfl⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy, rfl⟩)
    · split
      · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨z, List.mem_of_getElem? hz, rfl⟩)
      · exact List.mem_cons_self
  · intro c hc
    simp only [cardsOf, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hc
    exact hc.elim (List.mem_cons_of_mem _) fun e => e ▸ List.mem_cons_self
theorem quiet_join (x : Slot) : Quiet s (join s x).2 ∧ ∀ y, (join s x).2.wants[(join s x).1]? = some y → y.slot = x := by
  unfold join; split
  · rename_i w hw
    obtain ⟨y, a, b⟩ := findIdx?_getElem hw
    exact ⟨.refl s, fun z hz => by rw [a] at hz; cases hz; simpa using b⟩
  · have e := List.perm_insertIdx ({ slot := x } : Want) s.wants
      (List.findIdx_le_length (p := fun y : Want => x.below y.slot))
    refine ⟨.of rfl rfl rfl (fun _ h => h) (.refl _) ⟨fun q => ((e.map _).sum_eq.trans (by simp [freshIn])).le,
      fun c hc => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨y, hy, hc⟩ := List.mem_flatMap.1 hc
      rcases List.mem_cons.1 (e.mem_iff.1 hy) with rfl | hy
      · simp [cardsOf] at hc
      · exact List.mem_flatMap.2 ⟨y, hy, hc⟩
    · simp only [insertBy, List.getElem?_insertIdx_self, List.findIdx_le_length, if_true] at hy
      cases hy; rfl

/-- Validator p is counted among the announcers of a kept slot. -/
def heardBy (p : ℕ) (x : Slot) : State :=
  match s.kept.findIdx? (·.slot = x) with
  | some k => { s with kept := s.kept.modify k fun y => { y with heard := add y.heard p } }
  | none => s
theorem heardBy_eq (p : ℕ) (x : Slot) : ∃ l, heardBy s p x = { s with kept := l } ∧
    ∀ k ∈ l, k ∈ s.kept ∨ ∃ j ∈ s.kept, j.slot = x ∧ k = { j with heard := add j.heard p } := by
  unfold heardBy; split
  · rename_i k hk
    obtain ⟨y, a, b⟩ := findIdx?_getElem hk
    refine ⟨_, rfl, fun z hz => (mem_modify hz).imp id ?_⟩
    rintro ⟨j, hj, rfl⟩
    rw [a] at hj; cases hj
    exact ⟨y, List.mem_of_getElem? a, by simpa using b, rfl⟩
  · exact ⟨_, rfl, fun _ h => .inl h⟩
/-- An announcement from p is counted for a kept slot, and adds one offer at most. -/
theorem announced_steps (p : ℕ) (subject frame d : Bytes) : (announced C s now p subject frame d).2 = s ∨
    ∃ x shape t, readSubject subject C.payload = some x ∧ C.layout.shape frame = some shape ∧ Quiet s t ∧
      ((announced C s now p subject frame d).2 = heardBy t p x.slot ∨ ∃ u w due, Quiet (heardBy t p x.slot) u ∧
        (∀ y, u.wants[w]? = some y → y.slot = x.slot) ∧
        Quiet (u.onWant w (·.hear { peer := p, subject, frame, digest := d, shape } due))
          (announced C s now p subject frame d).2) := by
  unfold announced; split
  · exact .inl rfl
  · rename_i x shape e
    obtain ⟨x', e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨sh, e2, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    split
    · exact .inl rfl
    · extract_lets s₁ s₂ s₃
      have h₁ : Quiet s s₁ := .onPeer _ _ fun _ => rfl
      refine .inr ⟨x, shape, s₂, e1, e2, h₁.trans ((Quiet.fewer List.filter_sublist).trans (.drained _)), ?_⟩
      rw [show heardBy s₂ p x.slot = s₃ from rfl]
      clear_value s₃
      split
      · exact .inl rfl
      · obtain ⟨a, b⟩ := quiet_join s₃ x.slot
        generalize join s₃ x.slot = r at a b ⊢
        obtain ⟨w, s₄⟩ := r
        refine .inr ⟨s₄, w, after now C.grace, a, b, Quiet.trans ?_ (quiet_trim ..)⟩
        exact .onPeer _ p (f := fun y => { y with announced := addSlot y.announced x.slot }) fun _ => rfl

end Refine.ChainRelay.Spec.Tally
