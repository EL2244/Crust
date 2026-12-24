import GyreHelped.Links.Proof.Follow.Face
/-! # Moves that leave the processes alone: what `Rel` keeps -/
noncomputable section
namespace GyreHelped.Links.Hand
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t s' t' : State p L}

theorem heard_move (c : Core p) (mv : Engine.Move p L) (I : Engine.State p L) :
    eval X.g ((move (κ := κ) mv).serve (low X.H X.E X.sl X.ω) I) = X.ideal mv I := by
  rw [eval_serve]; rfl
theorem heard_done (mv : Engine.Move p L) (I : Engine.State p L) :
    eval X.g ((done (move (κ := κ) mv)).serve (low X.H X.E X.sl X.ω) I) = ((), (X.ideal mv I).2) := by
  rw [eval_serve, done, exec_map]; rfl
theorem ideal_eq (mv : Engine.Move p L) (h : ∀ a j u v, mv ≠ .round3 a j u v) (I : Engine.State p L) :
    X.ideal mv I = eval (fun x => eval X.g (oracleOf (κ := κ) x)) (answer X.H X.E X.sl X.ω mv I) := by
  rw [← eval_via]
  cases mv <;> first | rfl | exact (h _ _ _ _ rfl).elim

theorem named_mono (le : w.c.Le w'.c) {r V kid pk} (h : Named X w r V kid pk) : Named X w' r V kid pk :=
  let ⟨dg, a, b, c⟩ := h; ⟨dg, le.hashed _ a, b, le.get _ _ c⟩
theorem last_same (le : w.c.Le w'.c) (ks : w'.I.keys = w.I.keys) (sd : w.I.said <:+ w'.I.said) {j r V kid x o}
    (h : LastEcho X w j r V kid x o) : LastEcho X w' j r V kid x o :=
  let ⟨a, b, c, d, e, f⟩ := h
  ⟨by rw [Engine.State.keyProc, ks]; exact a, b, c, named_mono le d, sd.subset e, fun hj => le.kids _ _ (f hj)⟩
theorem batchTie_mono (le : w.c.Le w'.c) (sd : w.I.said <:+ w'.I.said) {x} (h : BatchTie X w x) : BatchTie X w' x where
  kid := let ⟨k, a, b⟩ := h.kid; ⟨k, le.kids _ _ a, b⟩
  made := h.made
  unjoined := h.unjoined
  joined rid hr := let ⟨ns, a, b, c, d⟩ := h.joined rid hr
    ⟨ns, le.get _ _ a, le.get _ _ b, c, fun e j f => sd.subset (d e j f)⟩
theorem keyTie_mono (le : w.c.Le w'.c) (ks : w'.I.keys = w.I.keys) (sd : w.I.said <:+ w'.I.said) (en : w'.b.ends = w.b.ends) {x}
    (h : KeyTie X w x) : KeyTie X w' x where
  rid := h.rid
  linked := en ▸ h.linked
  dg := le.get _ _ h.dg
  streams := h.streams
  own := h.own
  made := h.made
  said e j f := ⟨fun k a => ⟨sd.subset ((h.said e j f).1 k a).1, ((h.said e j f).1 k a).2⟩,
    fun v k a => sd.subset ((h.said e j f).2 v k a)⟩
  kid kid hk := let ⟨j, V, o, a, b⟩ := h.kid kid hk; ⟨j, V, o, a, last_same le ks sd b⟩
  passed e := let ⟨k, a, b⟩ := h.passed e; ⟨k, le.kids _ _ a, b⟩
theorem takeTie_mono (le : w.c.Le w'.c) {y lb} (h : TakeTie X w y lb) : TakeTie X w' y lb :=
  { h with label := le.label h.label }
theorem batchProc_mono (le : w.c.Le w'.c) {x} (h : BatchTie X w x) : w'.c.batchProc x = w.c.batchProc x := by
  unfold Core.batchProc
  cases e : x.rid with
  | none => rfl
  | some rid =>
    obtain ⟨ns, a, -⟩ := h.joined rid e
    simp only [Option.bind_some, a, le.get _ _ a]
/-- Each take has its label. -/
theorem take_tie (h : Rel X w s t) {y} (hy : y ∈ s.takes) : ∃ lb, TakeTie X w y lb ∧ (y.i, lb, y.face.masks) ∈ w.I.takes := by
  have := h.takes
  generalize s.takes = l at this hy
  generalize w.I.takes = l' at this
  induction this with
  | nil => cases hy
  | @cons a b _ _ ab _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨b.2.1, ab.2.1, by rw [← ab.1, ← ab.2.2]; exact List.mem_cons_self⟩
    · obtain ⟨lb, c, d⟩ := ih hy; exact ⟨lb, c, List.mem_cons_of_mem _ d⟩

/-- What the proof of a move must show when the processes and the rounds stay as they are. -/
structure Rest (X : Ctx p L κ) (w w' : St p L κ) (s s' t' : State p L) : Prop where
  wire : Wire X w'
  le : w.c.Le w'.c
  reached : Reached X.H X.E X.sl X.ω w'.I
  ext : Extends w.I w'.I
  coins : Coins X w'.I
  ends : w'.b.ends = w.b.ends
  made : w'.b.made = w.b.made
  starts : w'.c.starts = w.c.starts
  kids : w'.c.kids = w.c.kids
  ideal : w'.I.batches = w.I.batches ∧ w'.I.keys = w.I.keys ∧ w'.I.born = w.I.born ∧ w'.I.msg1 = w.I.msg1 ∧ w'.I.e2 = w.I.e2 ∧
    w'.I.v3 = w.I.v3
  real : s'.batches = s.batches ∧ s'.keys = s.keys ∧ s'.born = s.born ∧ s'.msg1 = s.msg1 ∧ s'.e2 = s.e2 ∧ s'.v3 = s.v3 ∧
    s'.chain = s.chain
  shadow : Shadow s' t'
  spent : w'.I.spent = s'.spent
  nonces : w'.I.nonces = s'.nonces.map fun e => (e.1, e.2.2.2)
  issued : w'.c.nonces = s'.nonces.map fun e => (e.1, e.2.1, e.2.2.1)
  cap : s'.nonces.length ≤ X.cap.n
  /-- No new take, or one whose attempts have not begun. -/
  takes : s'.takes = s.takes ∧ w'.I.takes = w.I.takes ∨ ∃ y lb, s'.takes = s.takes ++ [y] ∧
    w'.I.takes = w.I.takes ++ [(y.i, lb, y.face.masks)] ∧ TakeTie X w' y lb ∧ (∀ e ∈ w.I.takes, e.1 = y.i → e.2.1 ≠ lb) ∧
    ∀ y' ∈ s.takes, ¬ (y'.i = y.i ∧ y'.run = y.run ∧ y'.lab = y.lab)
  accepted : s'.accepted = s.accepted ∧ w'.I.accepted = w.I.accepted ∨ ∃ i r k rc, s'.accepted = s.accepted ++ [(i, r, k)] ∧
    w'.I.accepted = w.I.accepted ++ [(i, r, rc)] ∧ (i, r) ∉ s.accepted.map (fun e => (e.1, e.2.1)) ∧
    holderKey X.E X.sl X.ω w'.I i r = some k.2 ∧ (∃ V, w'.c.kids r = some (k.1, V)) ∧
    ∃ x ∈ s.keyProc (.inr i) r, x.core.dealNamed ≠ []

theorem took_append {y : Take p L} (e : s'.takes = s.takes ++ [y]) {a} (h : (s.took a).isSome) : (s'.took a).isSome := by
  unfold State.took at h ⊢
  rw [e, List.find?_append]
  cases e' : s.takes.find? _ with
  | none => rw [e'] at h; cases h
  | some z => rw [e'] at h; exact h

theorem frame (F : Facts X) (h : Rel X w s t) (r : Rest X w w' s s' t') : Rel X w' s' t' := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := r.ideal
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := r.real
  have sd := r.ext.said
  have kp (a u) : s'.keyProc a u = s.keyProc a u := by rw [State.keyProc, r2]; rfl
  have old : ∀ y ∈ s.takes, ∀ lb ∈ w'.c.label y.lab, ∀ g l, w'.I.msg1 (lb, g, l) y.i = s'.msg1 (y.i, y.run, y.lab, g, l) ∧
      w'.I.e2 (lb, g, l) y.i = s'.e2 (y.i, y.run, y.lab, g, l) ∧ w'.I.v3 (lb, g, l) y.i = s'.v3 (y.i, y.run, y.lab, g, l) := by
    intro y hy lb hl g l
    obtain ⟨lb', tt, -⟩ := take_tie h hy
    cases (r.le.label tt.label).symm.trans hl
    rw [i4, i5, i6, r4, r5, r6]; exact h.rounds y hy lb tt.label g l
  have tk : List.Forall₂ (fun y e => e.1 = y.i ∧ TakeTie X w' y e.2.1 ∧ e.2.2 = y.face.masks) s.takes w.I.takes :=
    h.takes.imp fun y e k => ⟨k.1, takeTie_mono r.le k.2.1, k.2.2⟩
  have st : ∀ e ∈ s.accepted, holderKey X.E X.sl X.ω w'.I e.1 e.2.1 = some e.2.2.2 ∧ ∃ V, w'.c.kids e.2.1 = some (e.2.2.1, V) :=
    fun e he => ⟨F.stored _ _ h.reached r.reached r.ext _ _ _ (h.stored e he).1, r.kids ▸ (h.stored e he).2⟩
  refine ⟨r.wire, r.shadow, r.reached, r.coins, ?_, by rw [i2, r2]; exact h.keys, by rw [i3, r3]; exact h.born, r.spent, r.nonces,
    ?_, ?_, by rw [r.starts, r1]; exact h.starts, r.issued, ⟨r1 ▸ h.caps.1, r2 ▸ h.caps.2.1, r.cap⟩,
    fun x hx => batchTie_mono r.le sd (h.batch x (r1 ▸ hx)), fun x hx => keyTie_mono r.le i2 sd r.ends (h.key x (r2 ▸ hx)),
    fun u k hk => ?_, ?_, ?_, fun u a b z hz => ?_, ?_, fun a m hm => ?_, fun a ha => ?_, ?_, ?_⟩
  · rw [i1, r1, h.batches]; exact List.map_congr_left fun x hx => (batchProc_mono r.le (h.batch x hx)).symm
  · rcases r.accepted with ⟨a, b⟩ | ⟨i, u, k, rc, a, b, -⟩ <;> rw [a, b]
    · exact h.accepted
    · simp [h.accepted]
  · rcases r.takes with ⟨a, b⟩ | ⟨y, lb, a, b, c, -⟩ <;> rw [a, b]
    · exact tk
    · exact List.rel_append tk (.cons ⟨rfl, c, rfl⟩ .nil)
  · obtain ⟨j, hj, x, o, e⟩ := h.kids u k (r.kids ▸ hk)
    exact ⟨j, hj, x, o, last_same r.le i2 sd e⟩
  · rcases r.accepted with ⟨a, -⟩ | ⟨i, u, k, rc, a, -, -, c, d, -⟩ <;> rw [a]
    · exact st
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact st e he
      · cases List.mem_singleton.1 he; exact ⟨c, d⟩
  · rcases r.accepted with ⟨a, -⟩ | ⟨i, u, k, rc, a, -, c, -⟩ <;> rw [a]
    · exact h.storedOnce
    · rw [List.map_append]
      exact List.Nodup.append h.storedOnce (List.nodup_singleton _) fun e he he' => c (by cases List.mem_singleton.1 he'; exact he)
  · obtain ⟨j, a1, a2, a3⟩ := h.made u a b z (r.made ▸ hz)
    exact ⟨j, a1, a2, F.vouchMono _ _ _ _ _ _ h.reached r.le r.ext a3⟩
  · rcases r.takes with ⟨a, -⟩ | ⟨y, lb, a, -, c, d, e⟩ <;> rw [a]
    · exact old
    intro y' hy lb' hl g l
    rcases List.mem_append.1 hy with hy | hy
    · exact old y' hy lb' hl g l
    cases List.mem_singleton.1 hy
    cases c.label.symm.trans hl
    have m1 : w.I.msg1 (lb, g, l) y.i = none := by
      by_contra hn
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 ((F.basic _ h.reached).1.sent _ _ (Option.isSome_iff_ne_none.2 hn)).2
      obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 hnm
      have := List.find?_some hz
      simp only [decide_eq_true_eq] at this
      exact d z (List.mem_of_find?_eq_some hz) this.1 this.2
    have m2 : s.msg1 (y.i, y.run, y.lab, g, l) = none := by
      by_contra hn
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 (h.begun _ (Option.isSome_iff_ne_none.2 hn))
      obtain ⟨z, hz, -⟩ := Option.bind_eq_some_iff.1 hnm
      have := List.find?_some hz
      simp only [decide_eq_true_eq] at this
      exact e z (List.mem_of_find?_eq_some hz) this
    have no {α : Type} {o : Option α} (k : ¬ o.isSome) : o = none := by simpa using k
    have a1 : w.I.e2 (lb, g, l) y.i = none := no fun k => by simpa [m1] using h.order.2 _ _ (.inl k)
    have a2 : w.I.v3 (lb, g, l) y.i = none := no fun k => by simpa [m1] using h.order.2 _ _ (.inr k)
    have a3 : s.e2 (y.i, y.run, y.lab, g, l) = none := no fun k => by simpa [m2] using h.order.1 _ (.inl k)
    have a4 : s.v3 (y.i, y.run, y.lab, g, l) = none := no fun k => by simpa [m2] using h.order.1 _ (.inr k)
    rw [i4, i5, i6, r4, r5, r6, m1, m2, a1, a2, a3, a4]
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨lb, a1, a2⟩ := h.chain a m (r4 ▸ hm)
    exact ⟨lb, r.le.label a1, by rw [r7, r5]; exact r.le.get _ _ a2⟩
  · have := h.begun a (r4 ▸ ha)
    rcases r.takes with ⟨e, -⟩ | ⟨y, lb, e, -⟩
    · rwa [State.took, e]
    · exact took_append e this
  · rw [r4, r5, r6, i4, i5, i6]; exact h.order
  · rcases r.accepted with ⟨a, -⟩ | ⟨i, u, k, rc, a, -, -, -, -, d⟩ <;> rw [a] <;> simp only [kp]
    · exact h.dealt
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h.dealt e he
      · cases List.mem_singleton.1 he; exact d
end GyreHelped.Links.Hand
