import GyreHelped.Links.Proof.Follow.HandoffMasks
/-! # A signer takes a hand-off -/
noncomputable section
namespace GyreHelped.Links.Hand
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t s' t' : State p L}

theorem ideal_accept {i : Fin p.N} {lb : Label p} {I : Engine.State p L} {nm k} (hk : (lb.req.nonces i).val = k)
    (h1 : I.nonces[k]? = some (i, true)) (h2 : i ∉ p.Cs ∧ lb.req.Rules ∧ i ∈ lb.req.signers) :
    (X.ideal (.accept i lb nm) I).2 = if (∀ a ∈ lb.req.senders, a ∉ p.Ch → (a, .label lb) ∈ I.said) ∧ lb.rid.run ∈ I.born ∧
        (holderKey X.E X.sl X.ω I i lb.rid.run).isSome then
      { I with nonces := I.nonces.set k (i, false), takes := I.takes ++ [(i, lb, nm)] }
    else { I with nonces := I.nonces.set k (i, false) } := by
  subst hk
  rw [ideal_eq _ (by simp)]
  simp only [answer, Engine.answerWith, h1, eval_pure, true_and, if_pos h2]
  exact apply_ite Prod.snd ..
theorem heard_take {c : Core p} {y : Take p L} {b} (e : c.label y.lab = some b) (I : Engine.State p L) :
    (X.heard c (.accept y True) I).2 = (X.ideal (.accept y.i b y.masks) I).2 := by
  simp only [Ctx.heard, hear, e, decide_true, Option.filter, if_true]
  exact congrArg Prod.snd (heard_done _ _)
theorem heard_strike (c : Core p) (y : Take p L) (I : Engine.State p L) : (X.heard c (.accept y False) I).2 =
    (X.ideal (.accept y.i ⟨⟨y.run, 0, fun _ => X.cap.above 0⟩, c.request X.cap y.rq, y.pub⟩ 0) I).2 := by
  simp only [Ctx.heard, hear]
  split
  · next h => simp at h
  · exact congrArg Prod.snd (heard_done _ _)
theorem set_map {α β : Type} {f : α → β} {l : List α} {k : ℕ} {a b : α} (hk : l[k]? = some a) (e : f b = f a) :
    (l.set k b).map f = l.map f := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  rw [List.map_set, e, ← List.map_set, List.set_getElem_self]
/-- After the ideal take or strike. -/
theorem after_accept (F : Facts X) (h : Rel X w s t) {i r v k lb nm} (hk : s.nonces[k]? = some (i, r, v, true)) {a b : List (Take p L)}
    (I : Engine.State p L) (hI : I = (X.ideal (.accept i lb nm) w.I).2) (hw : Wire X (w.at I)) {c}
    (e : I = { w.I with nonces := w.I.nonces.set k (i, false), takes := c }) (ht : b = a.map Take.face)
    (tk : a = s.takes ∧ c = w.I.takes ∨ ∃ y lb, a = s.takes ++ [y] ∧ c = w.I.takes ++ [(y.i, lb, y.face.masks)] ∧ TakeTie X w y lb ∧
      (∀ e ∈ w.I.takes, e.1 = y.i → e.2.1 ≠ lb) ∧ ∀ y' ∈ s.takes, ¬ (y'.i = y.i ∧ y'.run = y.run ∧ y'.lab = y.lab)) :
    Rel X (w.at I) { s with nonces := s.nonces.set k (i, r, v, false), takes := a }
      { t with nonces := s.nonces.set k (i, r, v, false), takes := b } := by
  have st := F.step _ (.accept i lb nm) h.reached
  have co := F.coins _ (.accept i lb nm) h.reached h.coins
  rw [← hI] at st co
  refine frame F h ⟨hw, .refl _, st.1, st.2, co, rfl, rfl, rfl, rfl, by rw [e]; simp [St.at], by simp,
    { h.shadow with nonces := rfl, takes := ht }, by rw [e]; exact h.spent,
    by rw [e]; simp [St.at, h.nonces, List.map_set], h.issued.trans (set_map hk (by rfl)).symm, by simpa using h.caps.2.2, ?_,
    .inl ⟨rfl, by rw [e]; rfl⟩⟩
  rw [e]
  exact tk.imp id fun ⟨y, lb, a1, a2, a3, a4⟩ => ⟨y, lb, a1, a2, { a3 with }, a4⟩

theorem moves_accept (O : Ops X) (F : Facts X) (i r rid rq pub τ) : Moves X (.accept i r rid rq pub τ) := fun w s t h => by
  have same : X.Sim (pure (false, s)) (pure (false, t)) w fun a b w' => a.1 = b.1 ∧ Rel X w' a.2 b.2 := .pure fun _ => ⟨rfl, h⟩
  obtain ⟨e1, e2, -⟩ := F.holderKey w s t i r h
  simp only [answerWith, h.shadow.nonces]
  rcases hs : s.holderKey X.E X.sl i r with _ | ⟨kid, key⟩ <;> rcases ht : t.holderKey X.E X.sl i r with _ | ⟨kid', key'⟩ <;>
    simp only [hs, ht, Option.map, reduceCtorEq, Option.some.injEq, Stored.bare, Prod.mk.injEq] at e1
  · exact same
  obtain rfl : kid = kid' := e1.1.symm
  rcases hx : s.nonces.idxOf? (i, r, rq.nonces i, true) with _ | k
  · exact same
  refine Ctx.Sim.ite .rfl (fun c => ?_) fun _ => same
  have hk : s.nonces[k]? = some (i, r, rq.nonces i, true) := by
    obtain ⟨lt, e, -⟩ := List.idxOf?_eq_some_iff.1 hx
    rw [List.getElem?_eq_getElem lt, e]
  refine (O.hash w _ h.wire).bind fun lab _ w1 ⟨a1, b1, hy, hw1, k1⟩ => ?_
  subst a1 b1
  have h1 := calm_none F h hw1 k1
  obtain ⟨-, hi, -, ⟨V, kd⟩, -⟩ := e2 _ hs
  have iss : w1.c.nonces[k]? = some (i, r, rq.nonces i) := by rw [h1.issued, List.getElem?_map, hk]; rfl
  have mean := label_meaning F hw1 (k1.le.kids _ _ kd) (List.mem_of_getElem? iss) hy
  refine (O.test w1 r _ _ _ τ hw1 fun _ _ => by
    rcases mean with e | ⟨b, rfl, e⟩ <;> simp only [Core.runIn, e, Option.map_some, Meaning.run]).bind
    fun u _ w2 ⟨e, said, hw2, k2⟩ => ?_
  subst e
  have lt : k < X.cap.n := (List.getElem?_eq_some_iff.1 hk).1.trans_le h.caps.2.2
  have num {w' : St p L κ} (e : w'.c.nonces = w1.c.nonces) : ((w'.c.request X.cap rq).nonces i).val = k := by
    simp only [Core.request, e]; exact number_eq hw1.noncesOnce iss lt
  have live {w' : St p L κ} (h' : Rel X w' s t) : w'.I.nonces[k]? = some (i, true) := by rw [h'.nonces, List.getElem?_map, hk]; rfl
  obtain ⟨a₀, ha₀, good⟩ := honest_sender X.ok c.1
  have h2 := calm_none F h1 hw2 k2
  refine Ctx.Sim.ite .rfl (fun ok => ?_) fun _ => ?_
  swap
  · refine Ctx.Sim.map ((O.told w2 _ _ hw2 (by trivial) (by trivial)).mono fun _ _ w3 ⟨_, _, e, hw3⟩ => ⟨rfl, ?_⟩)
    rw [heard_strike] at e
    subst e
    refine after_accept F h2 hk _ rfl hw3 ?_ h2.shadow.takes (.inl ⟨rfl, rfl⟩)
    refine (ideal_accept (by exact num k2.nonces) (live h2) ⟨hi, by exact c⟩).trans (if_neg ?_)
    rintro ⟨sd, -⟩
    obtain ⟨x, hx, -⟩ := ((F.basic _ h2.reached).1.said _ _ (sd a₀ ha₀ good)).2
    have := (List.getElem?_eq_some_iff.1 (member_iff.1 hx).1).1
    rw [h2.batches, List.length_map] at this
    have := h.caps.1
    simp only [Cap.above] at *
    omega
  have vouch (a) (ha : a ∈ rq.senders) (g : a ∉ p.Ch) : ∃ lb, w1.c.label (X.h (.label kid rid rq pub)) = some lb ∧ (a, .label lb) ∈ w1.I.said := by
    obtain ⟨j, -, e, v⟩ := h1.made _ _ _ _ (said ok (party (.inl a)) (mem_inter.2 ⟨mem_image_of_mem _ ha, (F.honest (.inl a)).2 g⟩))
    cases F.partyInl _ _ e
    exact v
  obtain ⟨lb, hl, -⟩ := vouch a₀ ha₀ good
  obtain ⟨b, rfl, e⟩ := mean.resolve_left fun e => by rw [label_get hl] at e; cases e
  cases (label_get hl).symm.trans e
  obtain ⟨-, -, up, -⟩ := (F.holderKey w2 s t i _ h2).2.1 _ hs
  refine (Ctx.Sim.mapM (T := ∅) (S := fun g v v' => ∀ a, ((a ∈ p.Ch → v' a = v a) ∧ (a ∉ p.Ch → v' a = 0)) ∧
      (a ∈ rq.senders → a ∉ p.Ch → v a = X.g (.inr (.stream ⟨b, w1.c.request X.cap rq, pub⟩ g a i))) ∧ (a ∉ rq.senders → v a = 0))
      rq.groups hw2 fun g _ w' hw' k' => Ctx.Sim.each hw' fun a w'' hw'' k'' =>
        sim_mask O F hw'' (k''.le.label (k'.le.label (k2.le.label hl))) rfl a i g false (me := .inr i) (peer := .inl a) rfl rfl
          (up_calm k'' (up_calm k' up)) (a ∈ rq.senders)).bind
    fun m m' w3 ⟨hm, hw3, k3⟩ => ?_
  have h3 := calm_none F h2 hw3 k3
  have l3 := k3.le.label (k2.le.label hl)
  refine (O.told w3 _ _ hw3 (by trivial) (by trivial)).bind fun _ _ w4 ⟨_, _, e4, hw4⟩ => .pure fun _ => ⟨rfl, ?_⟩
  rw [heard_take (by exact l3)] at e4
  subst e4
  let y : Take p L := ⟨i, b.run, X.h (.label kid rid rq pub), rq, pub, fun g => m.getD (rq.groups.idxOf g) 0⟩
  have face : (fun g => m'.getD (rq.groups.idxOf g) 0) = y.face.masks := funext fun g => funext fun a => by
    rcases getD_of_forall hm g with ⟨-, e⟩ | ⟨-, e, e'⟩
    · simp only [Take.face, y]; split; exacts [(e a).1.1 ‹_›, (e a).1.2 ‹_›]
    · simp only [Take.face, y, e, e', Pi.zero_apply, ite_self]
  have fresh : ∀ e ∈ w3.I.takes, e.1 = i → e.2.1 ≠ ⟨b, w1.c.request X.cap rq, pub⟩ := by
    rintro ⟨_, _, nm⟩ he rfl rfl
    have := ((F.basic _ h3.reached).1.takes _ _ _ he).2.2.2.2.1
    rw [num rfl, live h3] at this
    cases this
  obtain ⟨hk3, -⟩ := (F.holderKey w3 s t i _ h3).2.1 _ hs
  refine after_accept F h3 hk _ rfl hw4 ?_ (by rw [List.map_append, ← h3.shadow.takes, face]; rfl)
    (.inr ⟨y, _, rfl, rfl, ⟨l3, rfl, rfl, rfl, rfl, rfl, fun g hg a ha hc => ?_⟩, fresh, fun y' hy' e => ?_⟩)
  · refine (ideal_accept (by exact num rfl) (live h3) ⟨hi, by exact c⟩).trans ((if_pos ?_).trans (by rw [← face]))
    refine ⟨fun a ha g => ?_, (F.born _ h3.reached).2 i _ (by rw [hk3]; rfl), by rw [hk3]; rfl⟩
    obtain ⟨lb', e, sd⟩ := vouch a ha g
    cases hl.symm.trans e
    rw [k3.I, k2.I]; exact sd
  · rcases getD_of_forall hm g with ⟨-, e⟩ | ⟨e, -⟩
    · exact (e a).2.1 ha hc
    · exact (e hg).elim
  · obtain ⟨lb', tt, mem⟩ := take_tie h3 hy'
    have := tt.label
    rw [e.2.2] at this
    exact fresh _ mem e.1 (Option.some.inj (this.symm.trans l3))
end GyreHelped.Links.Hand
