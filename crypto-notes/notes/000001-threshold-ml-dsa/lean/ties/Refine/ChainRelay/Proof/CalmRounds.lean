import Refine.ChainRelay.Proof.CalmSteps
/-! The rounds of rules 4 and 5 are quiet: each ask uses up a fresh offer. -/
namespace Refine.ChainRelay.Spec.Tally
variable {C : Conf} (s : State) {now : ℕ}

theorem quiet_close (w : ℕ) : Quiet s (close C s now w) := by
  unfold close
  refine Quiet.trans (.foldl (fun t (g : ℕ × ℕ) => .mark t g.1 _) _ s) (.onWant _ _ fun x => ?_)
  split <;> exact .refl x
theorem quiet_park (w : ℕ) : Quiet s (park C s now w).2 := by
  unfold park; split
  · exact .refl s
  · extract_lets x handed s₁
    have h : Quiet s s₁ := by
      unfold s₁; split
      · exact .onWant _ _ fun x => .refl x
      · exact .refl s
    split
    · exact .refl s
    · exact (h.trans (quiet_close ..)).trans (.onWant _ _ fun x => .refl x)
theorem quiet_parkDue : Quiet s (parkDue C s now).2 := by
  unfold parkDue
  have : ∀ (l : List ℕ) (a : List ℕ) (t : State), Quiet t (l.foldl (fun (parked, t) w =>
      (if (park C t now w).1 then parked ++ [w] else parked, (park C t now w).2)) (a, t)).2 := by
    intro l; induction l with
    | nil => exact fun _ t => .refl t
    | cons w l ih => exact fun a t => (quiet_park t w).trans (ih _ _)
  exact this ..
theorem quiet_markLate : Quiet s (markLate C s now) := by
  refine .of rfl ?_ rfl (fun _ h => h) (.refl _) (.map (fun x => ⟨fun p => ?_, ?_⟩) _)
  · apply List.ext_getElem (by simp [markLate])
    intro i h1 h2
    simp only [markLate, List.getElem_map, List.getElem_mapIdx]
    split <;> rfl
  · simp only [freshIn, List.countP_map]
    refine (List.countP_congr fun o _ => ?_).le
    simp only [Function.comp]; split <;> rfl
  · simp only [cardsOf, List.map_map]
    rw [List.map_congr_left fun o _ => show _ = (x.slot, o.peer, o.digest, o.shape) by
      simp only [Function.comp]; split <;> rfl]
theorem quiet_pin (subject : Bytes) (j : ℕ) : Quiet s (pin C s now subject j) ∧ (pin C s now subject j).wants = s.wants := by
  unfold pin; split
  · split
    · exact ⟨.onPeer _ _ fun _ => rfl, rfl⟩
    · exact ⟨.refl s, rfl⟩
  · exact ⟨.refl s, rfl⟩
theorem quiet_claim (subject salt : Bytes) (l : List ℕ) :
    Quiet s (claim C now subject salt l s).2.2 ∧ (claim C now subject salt l s).2.2.wants = s.wants := by
  induction l generalizing s with
  | nil => exact ⟨.refl s, rfl⟩
  | cons j l ih =>
    have := ih (pin C s now subject j)
    exact ⟨(quiet_pin s subject j).1.trans this.1, this.2.trans (quiet_pin s subject j).2⟩
theorem claim_sizes (subject salt : Bytes) (l : List ℕ) : (claim C now subject salt l s).1.length = l.length ∧
    (claim C now subject salt l s).2.1.length ≤ 8 * l.length ∧ (claim C now subject salt l s).2.2.actions = s.actions := by
  induction l generalizing s with
  | nil => exact ⟨rfl, le_rfl, rfl⟩
  | cons j l ih =>
    obtain ⟨a, b, c⟩ := ih (pin C s now subject j)
    have : (pin C s now subject j).actions = s.actions := by
      unfold pin; split; split <;> rfl; rfl
    refine ⟨congrArg (· + 1) a, ?_, c.trans this⟩
    have : ∀ x : Option (Bytes × Bytes), ((x.map (C.print salt ·.2)).getD []).length ≤ 8 := by
      rintro (_ | x) <;> simp [Conf.print]
    have := this (part s subject j)
    refine List.length_append.le.trans ((Nat.add_le_add (?_ : _ ≤ 8) b).trans (by rw [List.length_cons]; omega))
    split
    · exact this
    · exact Nat.zero_le _

/-- A state with a slot that is out for its round. -/
structure Held (r r' : State × Want) : Prop where
  calm : Calm r.1 r'.1
  wants : r'.1.wants = r.1.wants
  down : ∀ p, pot r'.1 p + freshIn p r'.2 ≤ pot r.1 p + freshIn p r.2
  cards : cardsOf r'.2 ⊆ cardsOf r.2
  short : Short (cardsOf r.2) r.1.actions r'.1.actions
theorem Held.refl (r : State × Want) : Held r r :=
  ⟨.refl _, rfl, fun _ => le_rfl, fun _ h => h, fun _ _ h _ => .inl h⟩
theorem Held.thin (t : State) {x y : Want} (h : Thin y x) : Held (t, x) (t, y) :=
  ⟨.refl _, rfl, fun p => Nat.add_le_add_left (h.1 p) _, h.2, fun _ _ h _ => .inl h⟩
theorem Held.trans {a b c : State × Want} (h : Held a b) (h' : Held b c) : Held a c :=
  ⟨h.calm.trans h'.calm, h'.wants.trans h.wants, fun p => (h'.down p).trans (h.down p),
    fun _ c => h.cards (h'.cards c), h.short.trans h'.short h.cards⟩

theorem fresh_lt {x : Want} {k : ℕ} (h : (x.offer k).fresh) : k < x.offers.length := by
  by_contra c
  simp [Want.offer, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt c)] at h
theorem offer_onOffer (x : Want) {k j : ℕ} (f : Offer → Offer) (h : k ≠ j) : (x.onOffer k f).offer j = x.offer j := by
  simp [Want.offer, Want.onOffer, List.getD_eq_getElem?_getD, List.getElem?_modify, h]
theorem countP_spent {α : Type} (g : α → Bool) (f : α → α) (d : α) (h : ∀ x, ¬g (f x)) (l : List α) (k : ℕ)
    (hk : k < l.length) : (l.modify k f).countP g + (if g (l.getD k d) then 1 else 0) ≤ l.countP g := by
  induction l generalizing k with
  | nil => simp at hk
  | cons y l ih =>
    cases k with
    | zero => simp [List.countP_cons, h y]
    | succ k =>
      have := ih k (by simpa using hk)
      simp only [List.modify_succ_cons, List.countP_cons, List.getD_cons_succ]; omega

theorem held_ask (salt : Bytes) (hs : salt.length ≤ 16) (x : Want) (k : ℕ) (h : (x.offer k).fresh) : Held (s, x) (ask C s now salt x k) ∧
    ∀ j, k ≠ j → (ask C s now salt x k).2.offer j = x.offer j := by
  unfold ask; extract_lets +onlyGivenNames o
  obtain ⟨q, e⟩ := quiet_claim (C := C) (now := now) s o.subject salt o.shape.signers
  obtain ⟨z1, z2, z3⟩ := claim_sizes (C := C) (now := now) s o.subject salt o.shape.signers
  generalize claim C now o.subject salt o.shape.signers s = r at q e z1 z2 z3
  obtain ⟨bits, prints, s₁⟩ := r
  dsimp only at q e z1 z2 z3 ⊢
  have ho : x.offers.getD k o = o := by
    simp [o, Want.offer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (fresh_lt h)]
  refine ⟨⟨?_, e, fun p => ?_, (thin_onOffer x k (f := fun y => { y with fresh := false, opened := some now, running := true })
    fun _ => ⟨rfl, rfl, rfl, by simp⟩).2, fun p a ha _ => ?_⟩, fun j hj => offer_onOffer x _ hj⟩
  · refine Calm.trans ?_ (Quiet.onPeer _ o.peer (f := fun y => { y with since := 0, asked := s.step }) fun _ => rfl).toCalm
    refine Calm.trans ?_ (Quiet.count ..).toCalm
    refine q.toCalm.trans (.of (a := [_]) rfl ?_ rfl rfl (fun _ h => h) (.refl _))
    simp only [List.mem_singleton, forall_eq, plain, Message.encode, List.cons_append, tagged_cons]; decide
  · have := q.down p
    have := countP_spent (fun o : Offer => decide (o.peer = p ∧ o.fresh))
      (fun y => { y with fresh := false, opened := some now, running := true }) o (by simp) x.offers k (fresh_lt h)
    rw [ho] at this
    have hf : o.fresh = true := h
    simp only [pot, asks, freshIn, State.onPeer, State.count, State.emit, Want.onOffer, List.countP_append,
      List.countP_singleton, Action.sendsTo] at *
    split_ifs at * <;> simp_all <;> omega
  · rcases List.mem_append.1 ha with c | c
    · exact .inl (z3 ▸ c)
    · cases List.mem_singleton.1 c
      refine .inr ⟨(x.slot, o.peer, o.digest, o.shape), List.mem_map.2 ⟨o, ?_, rfl⟩, ?_⟩
      · rw [← ho, List.getD_eq_getElem _ _ (fresh_lt h)]; exact List.getElem_mem _
      · simp only [Message.encode, List.length_cons, List.length_append, writeBits_length, z1]; omega

theorem held_round (salt : Bytes) (hs : salt.length ≤ 16) (width : ℕ) (ks : List ℕ) (count gap most : ℕ) (r : State × Want) (hn : ks.Nodup)
    (hf : ∀ k ∈ ks, (r.2.offer k).fresh) : Held r (round C now salt width ks count gap most r) := by
  induction ks generalizing count gap most r with
  | nil => exact .refl r
  | cons k ks ih =>
    obtain ⟨t, x⟩ := r
    unfold round; dsimp only; split
    · exact .refl _
    · obtain ⟨a, b⟩ := held_ask (C := C) (now := now) t salt hs x k (hf k (by simp))
      obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
      exact a.trans (ih _ _ _ _ h2 fun j hj => by
        rw [b j fun e => h1 (e ▸ hj)]; exact hf j (by simp [hj]))

theorem held_again (l : List (ℕ × Bytes)) (r : State × Want) : Held r (l.foldl giveAgain r) ∧
    ∀ j, j ∉ l.map (·.1) → (l.foldl giveAgain r).2.offer j = r.2.offer j := by
  induction l generalizing r with
  | nil => exact ⟨.refl r, fun _ _ => rfl⟩
  | cons a l ih =>
    have q : Quiet r.1 (giveAgain r a).1 :=
      ((Quiet.mark ..).trans (.count ..)).trans (.deliver ..)
    have th : Thin (giveAgain r a).2 r.2 := thin_onOffer _ _ fun _ => ⟨rfl, rfl, rfl, by simp⟩
    have h : Held r (giveAgain r a) := ⟨q.toCalm, rfl, fun p => Nat.add_le_add (q.down p) (th.1 p), th.2,
      fun _ _ c _ => .inl ((List.mem_append.1 c).resolve_right (by simp))⟩
    refine ⟨h.trans (ih _).1, fun j hj => ?_⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    exact ((ih _).2 j hj.2).trans (offer_onOffer _ _ (Ne.symm hj.1))

/-- The offers to ask are fresh and distinct, and none of them is given again. -/
def Fine (x : Want) (i : ℕ) (v : Survey) : Prop :=
  (v.order.map (·.2)).Nodup ∧ (∀ k ∈ v.order.map (·.2), k < i ∧ (x.offer k).fresh ∧ k ∉ v.again.map (·.1)) ∧
    ∀ k ∈ v.again.map (·.1), k < i
theorem survey_fine (x : Want) (secret : ℕ) : Fine x x.offers.length (survey C s x secret) := by
  unfold survey
  generalize x.offers.length = n
  induction n with
  | zero => simp [Fine]
  | succ i ih =>
    rw [List.range_succ, List.foldl_append]
    generalize List.foldl _ _ (List.range i) = v at ih
    obtain ⟨h1, h2, h3⟩ := ih
    have same : Fine x (i + 1) v :=
      ⟨h1, fun k hk => ⟨by have := (h2 k hk).1; omega, (h2 k hk).2⟩, fun k hk => by have := h3 k hk; omega⟩
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rename_i c
      unfold look; dsimp only; split
      · split
        · refine ⟨h1, fun k hk => ⟨(same.2.1 k hk).1, (h2 k hk).2.1, ?_⟩, fun k hk => ?_⟩
          · have := h2 k hk
            simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or]
            exact ⟨this.2.2, by omega⟩
          · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hk
            rcases hk with hk | rfl
            exacts [same.2.2 k hk, by omega]
        · exact same
      · split
        · exact same
        · have e := fun a : List ℕ × ℕ => (List.perm_insertIdx a v.order (List.findIdx_le_length
            (p := fun b => decide (a.1 < b.1)))).map (·.2)
          refine ⟨(e _).nodup_iff.2 (List.nodup_cons.2 ⟨fun hk => Nat.lt_irrefl _ (h2 _ hk).1, h1⟩), fun k hk => ?_, same.2.2⟩
          rcases List.mem_cons.1 ((e _).mem_iff.1 hk) with rfl | hk
          · exact ⟨Nat.lt_succ_self _, c.2.1, fun hk => Nat.lt_irrefl _ (h3 _ hk)⟩
          · exact same.2.1 k hk
    · exact same

theorem sum_set (p : ℕ) (l : List Want) (w : ℕ) (d y u : Want) (hd : freshIn p d = 0) (hy : freshIn p y = 0) :
    ((l.set w y).map (freshIn p)).sum + freshIn p (l.getD w d) ≤ (l.map (freshIn p)).sum ∧
    (((l.set w y).set w u).map (freshIn p)).sum ≤ ((l.set w y).map (freshIn p)).sum + freshIn p u := by
  induction l generalizing w with
  | nil => simp [hd]
  | cons x l ih =>
    cases w with
    | zero => simp [hy]; omega
    | succ w => have := ih w; simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getD_cons_succ]; omega

/-- The slot w, which was taken out of s₁, comes back as u. -/
theorem quiet_back {s₁ t : State} {w : ℕ} {x u : Want} (hx : x.offers = (s₁.want w).offers) (hx' : x.slot = (s₁.want w).slot)
    (h : Held ({ s₁ with wants := s₁.wants.set w { slot := (s₁.want w).slot } }, x) (t, u)) :
    Quiet s₁ { t with wants := t.wants.set w u } := by
  have a : Calm s₁ { s₁ with wants := s₁.wants.set w { slot := (s₁.want w).slot } } :=
    .of (a := []) (by simp) (by simp) rfl rfl (fun _ h => h) (.refl _)
  have b : Calm t { t with wants := t.wants.set w u } := .of (a := []) (by simp) (by simp) rfl rfl (fun _ h => h) (.refl _)
  have e : t.wants = s₁.wants.set w { slot := (s₁.want w).slot } := h.wants
  have c : cardsOf x ⊆ cards s₁.wants := by
    rw [show cardsOf x = cardsOf (s₁.want w) by simp only [cardsOf, hx, hx']]
    intro y hy
    by_cases hw : w < s₁.wants.length
    · exact List.mem_flatMap.2 ⟨_, by rw [State.want, List.getD_eq_getElem _ _ hw]; exact List.getElem_mem _, hy⟩
    · simp [State.want, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hw), cardsOf] at hy
  refine ⟨(a.trans h.calm).trans b, fun p => ?_, fun y hy => ?_,
    fun p m hm ht => (h.short p m hm ht).imp id fun ⟨y, hy, l⟩ => ⟨y, c hy, l⟩⟩
  swap
  · obtain ⟨z, hz, hy'⟩ := List.mem_flatMap.1 hy
    rw [e, List.set_set] at hz
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · exact List.mem_flatMap.2 ⟨z, hz, hy'⟩
    · exact c (h.cards hy')
  have := h.down p
  have := sum_set p s₁.wants w { slot := ⟨0, .notarize⟩ } { slot := (s₁.want w).slot } u rfl rfl
  have : freshIn p x = freshIn p (s₁.wants.getD w { slot := ⟨0, .notarize⟩ }) := by simp only [freshIn, hx]; rfl
  simp only [pot] at *; simp only [e] at *; omega

theorem quiet_pursue (w : ℕ) : Quiet s (pursue C s now w) := by
  unfold pursue; extract_lets +onlyGivenNames s₁
  have h₁ : Quiet s s₁ := (quiet_close s w).trans (.stepped _)
  clear_value s₁
  have hs : (draw C s₁).1.length ≤ 16 := List.length_take_le ..
  generalize draw C s₁ = ds at hs
  obtain ⟨salt, secret⟩ := ds
  dsimp -zeta only
  extract_lets +onlyGivenNames old x s₂ v
  obtain ⟨f1, f2, -⟩ : Fine x x.offers.length v := survey_fine s₂ x secret
  obtain ⟨a, b⟩ := held_again v.again (s₂, x)
  clear_value v
  generalize v.again.foldl giveAgain (s₂, x) = r at a b
  obtain ⟨s₃, y⟩ := r
  dsimp -zeta only; split
  · rename_i k m _
    refine Quiet.trans ?_ (quiet_deliver ..)
    refine Quiet.trans ?_ (.count ..)
    exact h₁.trans (quiet_back (x := x) rfl rfl (a.trans (.thin s₃
      (thin_onOffer y k (f := fun o => { o with fresh := false }) fun _ => ⟨rfl, rfl, rfl, by simp⟩))))
  · extract_lets +onlyGivenNames z
    have hz : z.offers = y.offers := by
      unfold z Want.rest; split_ifs <;> rfl
    have c : Held (s₃, y) (s₃, z) := .thin s₃ (by unfold z Want.rest; split_ifs <;> exact .refl y)
    have d := held_round (C := C) (now := now) salt hs (plus z.reach 1) _ 0 0 0 (s₃, z) f1 fun k hk => by
      have := b k (f2 k hk).2.2
      simp only [Want.offer] at this ⊢
      rw [hz, this]; exact (f2 k hk).2.1
    generalize round C now salt _ _ 0 0 0 (s₃, z) = r at d
    exact h₁.trans (quiet_back (x := x) rfl rfl ((a.trans c).trans d))

theorem quiet_askInTurn (last : Bool) (w k : ℕ) (h : ((s.want w).offer k).fresh) : Quiet s (askInTurn C s now last w k) := by
  unfold askInTurn; extract_lets +onlyGivenNames s₁ x r
  have a : Held (_, x) r := (held_ask (C := C) (now := now) _ (draw C s₁).1 (List.length_take_le ..) x k h).1
  have b : Held (r.1, r.2) (r.1, { r.2 with reach := x.reach, asked := x.asked, due := some (x.due.getD (after now C.timeout)) }) :=
    .thin r.1 (.refl r.2)
  exact ((Quiet.stepped s).trans (quiet_back (x := x) rfl rfl (a.trans b))).trans (.onPeer _ _ fun _ => rfl)
theorem quiet_takeTurn : Quiet s (takeTurn C s now) :=
  takeTurn_keeps (P := Quiet s) (.refl s) (fun t last w k ht _ _ h => ht.trans (quiet_askInTurn t last w k h))
    fun _ _ _ ht => ht.trans (.of rfl rfl rfl (fun _ h => h) (.refl _) (.refl _))

theorem quiet_search : Quiet s (search C s now) := by
  unfold search
  have h : Quiet s (if due s now = [] then s else markLate C s now) := by
    split; exacts [.refl s, quiet_markLate s]
  have h₁ := h.trans (quiet_parkDue (C := C) (now := now) _)
  generalize parkDue C _ now = r at h₁
  obtain ⟨parked, s₁⟩ := r
  dsimp -zeta only at h₁ ⊢
  extract_lets s₂ s₃ s₄
  have h₄ : Quiet s₃ s₄ := ite_keeps (quiet_takeTurn _) (.refl _)
  have h₂ : Quiet s₁ s₂ := .foldl (fun t w => quiet_pursue t w) _ _
  have h₃ : Quiet s₂ s₃ := .foldl (fun t w => by split; exacts [quiet_pursue t w, .refl t]) _ _
  refine (((h₁.trans h₂).trans h₃).trans h₄).trans (Quiet.trans ?_ (quiet_expire _))
  split; exacts [quiet_replay _, .refl _]

end Refine.ChainRelay.Spec.Tally
