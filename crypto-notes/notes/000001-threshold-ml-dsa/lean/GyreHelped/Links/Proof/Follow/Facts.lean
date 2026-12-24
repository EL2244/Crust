import GyreHelped.Links.Proof.Follow.FactsSame
/-! # The facts on the engine's code that the proofs of the moves take -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t : State p L}

theorem LastEcho.le (le : w.c.Le w'.c) (hI : w'.I = w.I) {j r V kid x o} (h : LastEcho X w j r V kid x o) :
    LastEcho X w' j r V kid x o :=
  ⟨hI ▸ h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono le, hI ▸ h.2.2.2.2.1, fun hj => le.kids _ _ (h.2.2.2.2.2 hj)⟩
theorem forall₂_of_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {a} (ha : a ∈ l) :
    ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons r _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨b, hb, r⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, r⟩
theorem rel_calm {T} (h : Rel X w s t) (hw : Wire X w') (k : Calm T w w')
    (hT : ∀ r a b z, .tag r a b z ∈ T → ∃ j, j ∉ p.Ch ∧ a = party (.inl j) ∧ Vouches X w' r j b z) : Rel X w' s t := by
  have hI := k.I; have le := k.le
  have ext : Extends w.I w'.I := hI ▸ Extends.refl _
  exact {
    wire := hw, shadow := h.shadow, reached := hI ▸ h.reached, coins := hI ▸ h.coins
    batches := by
      rw [hI, h.batches]
      refine List.map_congr_left fun x hx => ?_
      unfold Core.batchProc
      cases e : x.rid with
      | none => rfl
      | some rid =>
        obtain ⟨ns, h1, -⟩ := (h.batch x hx).joined rid e
        simp only [Option.bind_some, h1, le.get _ _ h1]
    keys := hI ▸ h.keys, born := hI ▸ h.born, spent := hI ▸ h.spent, nonces := hI ▸ h.nonces, accepted := hI ▸ h.accepted
    takes := by
      rw [hI]
      exact h.takes.imp fun y e a => ⟨a.1, { a.2.1 with label := le.label a.2.1.label }, a.2.2⟩
    starts := k.starts ▸ h.starts, issued := k.nonces ▸ h.issued, caps := h.caps
    batch := fun x hx => let b := h.batch x hx
      ⟨k.kids ▸ b.kid, b.made, b.unjoined, fun rid e => let ⟨ns, h1, h2, h3, h4⟩ := b.joined rid e
        ⟨ns, le.get _ _ h1, le.get _ _ h2, h3, hI ▸ h4⟩⟩
    key := fun x hx => let b := h.key x hx
      ⟨b.rid, k.ends ▸ b.linked, le.get _ _ b.dg, b.streams, b.own, b.made, hI ▸ b.said,
        fun kid e => let ⟨j, V, o, h1, h2⟩ := b.kid kid e; ⟨j, V, o, h1, h2.le le hI⟩, k.kids ▸ b.passed⟩
    kids := fun r c e => let ⟨j, hj, x, o, a⟩ := h.kids r c (k.kids ▸ e); ⟨j, hj, x, o, a.le le hI⟩
    stored := fun e he => by rw [hI, k.kids]; exact h.stored e he
    storedOnce := h.storedOnce
    made := fun r a b z e => (k.made _ e).elim (fun e => let ⟨j, h1, h2, h3⟩ := h.made r a b z e
      ⟨j, h1, h2, vouch_mono h.reached le ext h3⟩) (hT r a b z)
    rounds := fun y hy lb e => by
      obtain ⟨b, -, -, a, -⟩ := forall₂_of_left h.takes hy
      obtain rfl : b.2.1 = lb := Option.some.inj ((le.label a.label).symm.trans e)
      rw [hI]; exact h.rounds y hy _ a.label
    chain := fun a m e => let ⟨lb, h1, h2⟩ := h.chain a m e; ⟨lb, le.label h1, le.get _ _ h2⟩
    begun := h.begun, order := hI ▸ h.order, dealt := h.dealt }

/-! ## Keys -/
theorem Rel.keyProcI (h : Rel X w s t) (a r) : w.I.keyProc a r = (s.keyProc a r).map (·.face.core) := by
  unfold Engine.State.keyProc State.keyProc; rw [h.keys, List.find?_map]; rfl
theorem Rel.keyProcT (h : Rel X w s t) (a r) : t.keyProc a r = (s.keyProc a r).map Proc.face := by
  unfold State.keyProc; rw [h.shadow.keys, List.find?_map]; rfl
theorem counted_face {k : ℕ} {x : Proc p L k} (h : Engine.Counted x.face.core) : Engine.Counted x.core :=
  ⟨h.got, by simpa [Proc.face] using h.takeNamed, by simpa [Proc.face] using h.dealNamed, h.counts,
    fun hl => ⟨by simpa [Proc.face] using (h.deals hl).1, (h.deals hl).2⟩⟩
theorem keyProc_mem' {a r} {x : Proc p L 1} (hx : s.keyProc a r = some x) : x ∈ s.keys ∧ x.core.party = a ∧ x.core.run = r :=
  ⟨List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩
theorem Rel.keyOk (h : Rel X w s t) {a r x} (hx : s.keyProc a r = some x) : KeyOk X.E X.sl X.ω w.I x.face.core :=
  (Reached.core h.reached).keyProc (a := a) (r := r) (by rw [h.keyProcI, hx]; rfl)
theorem Rel.firstPass_eq (h : Rel X w s t) {a r x} (hx : s.keyProc a r = some x) :
    firstPass (x.keyAt X.E X.sl) x.core.view = firstPass (x.face.core.keyAt X.E X.sl X.ω) x.core.view := by
  have ok := h.keyOk hx
  exact findSome_congr fun W hW => by
    rw [(keyAt_tie X w x W (h.key x (keyProc_mem' hx).1) ok.honest (counted_face ok.counted)
      (takesIn_mono ((List.mem_inits _ _).1 hW))).1]
theorem firstPass_shape (E : Rho → Mat) (sl : Key.Slots L) (x : Proc p L 1) (V) :
    (firstPass (x.face.keyAt E sl) V).map (Key.Held.map Luck.nil) = (firstPass (x.keyAt E sl) V).map (Key.Held.map Luck.nil) := by
  unfold firstPass
  rw [List.map_findSome?, List.map_findSome?]
  refine findSome_congr fun W _ => ?_
  have := key_shape E sl x W
  simp only [Function.comp_apply]
  generalize x.face.keyAt E sl W = c at this ⊢; generalize x.keyAt E sl W = c' at this ⊢
  cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq, Plan.pass.injEq] at this <;> first | rfl | simp [this]
theorem rel_helperKey (h : Rel X w s t) (j r) :
    ((t.helperKey X.E X.sl j r).map fun k => (k.1, k.2.map Luck.nil)) = ((s.helperKey X.E X.sl j r).map fun k => (k.1, k.2.map Luck.nil)) ∧
    ∀ k ∈ s.helperKey X.E X.sl j r, helperKey X.E X.sl X.ω w.I j r = some k.2 ∧ j ∉ p.Ch ∧ w.Up r (.inl j) ∧
      (∃ V, w.c.kids r = some (k.1, V)) ∧ ∃ x ∈ s.keyProc (.inl j) r, x.core.dealNamed ≠ [] := by
  refine ⟨?_, fun k hk => ?_⟩
  · unfold State.helperKey
    rw [h.keyProcT]
    cases s.keyProc (.inl j) r with
    | none => rfl
    | some x =>
      have := firstPass_shape X.E X.sl x x.core.view
      rw [Option.map_some, Option.bind_some, Option.bind_some, show x.face.kid = x.kid from rfl,
        show x.face.core.view = x.core.view from rfl]
      generalize firstPass (x.face.keyAt X.E X.sl) x.core.view = a at this ⊢
      generalize firstPass (x.keyAt X.E X.sl) x.core.view = b at this ⊢
      cases x.kid <;> cases a <;> cases b <;> simp_all
  · obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨kid, h1, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨o, h2, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨m1, m2, m3⟩ := keyProc_mem' hx
    have tie := h.key x m1
    have ok := h.keyOk hx
    rw [h.firstPass_eq hx] at h2
    obtain ⟨c, c1, c2⟩ := tie.passed (by rw [h2]; rfl)
    obtain ⟨W, hW, e⟩ := Luck.firstPass_some h2
    refine ⟨by unfold helperKey; rw [h.keyProcI, hx]; exact h2, by have := ok.honest; rwa [show x.face.core.party = _ from m2] at this,
      by have := tie.linked; rwa [m2, m3] at this, ⟨c.2, by rw [← m3, c1, Option.some.inj (h1.symm.trans c2)]⟩, x, hx, ?_⟩
    have a := takesIn_mono hW
    have b := (counted_face ok.counted).dealNamed
    rw [(last_counts (.inr e)).1] at a
    exact List.length_pos_iff.1 (by omega)
theorem find_map_eq {α β γ : Type} {l : List α} {l' : List β} {f : α → γ} {g : β → γ} (e : l.map f = l'.map g) (P : γ → Bool) :
    (l.find? fun a => P (f a)).map f = (l'.find? fun b => P (g b)).map g := by
  have a := List.find?_map (f := f) (l := l) (p := P)
  have b := List.find?_map (f := g) (l := l') (p := P)
  rw [e, b] at a; exact a.symm
theorem rel_holderKey (h : Rel X w s t) (i r) :
    (t.holderKey X.E X.sl i r).map Stored.bare = (s.holderKey X.E X.sl i r).map Stored.bare ∧
    (∀ k ∈ s.holderKey X.E X.sl i r, holderKey X.E X.sl X.ω w.I i r = some k.2 ∧ i ∉ p.Cs ∧ w.Up r (.inr i) ∧
      (∃ V, w.c.kids r = some (k.1, V)) ∧ ((s.keyProc (keyDealer i) r).map (·.key)).getD 0 = X.ω.key r i) ∧
    ((holderKey X.E X.sl X.ω w.I i r).isSome → (s.holderKey X.E X.sl i r).isSome) := by
  have own {x} (hx : s.keyProc (keyDealer i) r = some x) (hd : x.core.dealNamed ≠ []) :
      ((s.keyProc (keyDealer i) r).map (·.key)).getD 0 = X.ω.key r i := by
    obtain ⟨m1, m2, m3⟩ := keyProc_mem' hx
    rw [hx, ← m3]; exact ((h.key x m1).own hd).1 i (by rw [m2, holderOf_keyDealer]; rfl)
  by_cases A : p.settingA = true
  · by_cases hi : i.val < p.M
    swap; · simp [State.holderKey, holderKey, A, hi]
    have kd : keyDealer i = .inl ⟨i, hi⟩ := by simp [keyDealer, A, hi]
    obtain ⟨a, b⟩ := rel_helperKey h ⟨i, hi⟩ r
    simp only [State.holderKey, holderKey, A, if_true, dif_pos hi]
    refine ⟨?_, fun k hk => ?_, fun hk => ?_⟩
    · have := congrArg (Option.map fun k : Digest × Key.Held PUnit p.N L.ℓ X.sl.d => (k.1, k.2.rho, k.2.t)) a
      simp only [Option.map_map, Function.comp_def] at this ⊢
      exact this
    · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hk
      obtain ⟨b1, b2, b3, b4, x, hx, hd⟩ := b o ho
      refine ⟨by rw [b1]; rfl, fun c => b2 ((bad_keyDealer X.ok i).2 c |> fun e => by rwa [kd] at e), ?_, b4, own (kd ▸ hx) hd⟩
      unfold St.Up at b3 ⊢; rwa [← party_keyDealer, kd]
    · rw [Option.isSome_map] at hk ⊢
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hk
      obtain ⟨y, hy, ho⟩ := Option.bind_eq_some_iff.1 ho
      rw [h.keyProcI] at hy
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨c, -, c2⟩ := (h.key x (keyProc_mem' hx).1).passed (by rw [show x.core.view = x.face.core.view from rfl, ho]; rfl)
      simp only [State.helperKey, hx, c2, Option.bind_some, h.firstPass_eq hx, Option.isSome_map]
      rw [show x.core.view = x.face.core.view from rfl, ho]; rfl
  · have kd : keyDealer i = .inr i := by simp [keyDealer, A]
    refine ⟨?_, fun k hk => ?_, fun hk => ?_⟩
    · have := congrArg (Option.map (·.2.2)) (find_map_eq h.shadow.accepted fun e => decide (e.1 = i ∧ e.2.1 = r))
      simp only [State.holderKey, if_neg A, Option.map_map]
      simpa only [Option.map_map, comp_def] using this
    · simp only [State.holderKey, A] at hk
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hk
      have hm := List.mem_of_find?_eq_some he
      obtain ⟨rfl, rfl⟩ : e.1 = i ∧ e.2.1 = r := by simpa using List.find?_some he
      obtain ⟨x, hx, hd⟩ := h.dealt e hm
      obtain ⟨m1, m2, m3⟩ := keyProc_mem' hx
      refine ⟨(h.stored e hm).1, by have := (h.keyOk hx).honest; rwa [show x.face.core.party = _ from m2] at this,
        by have := (h.key x m1).linked; rwa [m2, m3] at this, (h.stored e hm).2, own (kd ▸ hx) hd⟩
    · have := congrArg Option.isSome (find_map_eq h.accepted fun e => decide (e.1 = i ∧ e.2 = r))
      simp only [Option.isSome_map] at this
      simp only [State.holderKey, if_neg A, Option.isSome_map]
      simp only [holderKey, if_neg A] at hk
      exact this ▸ Option.isSome_of_isSome_bind hk

/-- **The facts.** -/
theorem facts (X : Ctx p L κ) : Facts X where
  honest := party_honest X.ok
  partyInl _ _ := party_inl_inj
  partyInr _ _ := party_inr_inj
  holder i := ⟨by rw [role_party_inr, holderOf_keyDealer], party_keyDealer i, holderOf_keyDealer i⟩
  helper := role_party_inl
  basic _ h := ⟨Reached.basic h, Reached.core h⟩
  step I mv h := ⟨h.tail (ideal_next X mv I), Next.extends _ _ _ _ (ideal_next X mv I)⟩
  coins _ mv := coins_step X mv
  held x _ ns V i := held_tie x ns V i
  sent x d ns i j b h hj hh hi := by
    unfold Engine.Proc.streams; rw [← hj]; exact stream_out ns h (by rwa [hj]) hi (.inl rfl)
  sentLocal _ cnt _ _ _ := sent_local cnt
  signAt x ns V := signAt_tie X.E x ns V
  keyAt := keyAt_tie X
  formsSent _ := formsSent_tie X.sl
  toHolders _ o := toHolders_tie X.sl o
  signShape := sign_shape X.E
  keyShape := key_shape X.E X.sl
  sameBatch _ hr hc _ _ _ _ _ _ _ := same_batch hr hc
  sameKey _ _ hc _ _ _ _ _ _ _ := same_key hc
  last x V W o h hW _ := last_echo x V W o h hW
  born _ h := ⟨(reached_born h).said, fun _ _ => born_of_key X.ok h⟩
  stored _ _ h _ e _ _ _ := holderKey_stable (Reached.core h) e
  lastMono _ _ _ _ _ _ _ _ hr le e := last_mono hr le e
  vouchMono _ _ _ _ _ _ hr le e := vouch_mono hr le e
  calm _ _ _ _ _ := rel_calm
  helperKey _ _ _ j r h := ⟨(rel_helperKey h j r).1, fun k hk => let ⟨a, b, c, d, _⟩ := (rel_helperKey h j r).2 k hk; ⟨a, b, c, d⟩⟩
  holderKey _ _ _ i r h := rel_holderKey h i r
  runOf _ _ _ h := runOf_kids h
end GyreHelped.Links
