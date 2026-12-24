import Block.Proof.Second.Acts
/-! # Naming and drawing a session keep the facts -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J J' : Joint} {s : Said}

/-- The state changes at the session `sid` alone, which was not drawn. -/
structure Apart (J J' : Joint) (sid : ℕ) : Prop where
  was : J.b.drawn sid = none
  named : ∀ x y, J.b.named x = some y → J'.b.named x = some y
  back : ∀ x ≠ sid, J'.b.named x = J.b.named x
  drawn : ∀ x ≠ sid, J'.b.drawn x = J.b.drawn x
  (B : J'.B = J.B) (s : J'.u.s = J.u.s)
  u : ∀ x ≠ sid, J'.u.keying x = J.u.keying x ∧ J'.u.batch x = J.u.batch x ∧ J'.u.y x = J.u.y x
  n : J'.n.second = J.n.second ∧ J'.n.round = J.n.round ∧ J'.n.check = J.n.check ∧ ∀ x ≠ sid, J'.n.first x = J.n.first x
  p : J'.p.key = J.p.key ∧ J'.p.signed = J.p.signed ∧ J'.p.tries = J.p.tries ∧
    ∀ x ≠ sid, J'.p.keying x = J.p.keying x ∧ J'.p.batch x = J.p.batch x
namespace Apart
variable {sid : ℕ} (e : Apart J J' sid)
include e
theorem ne {x t} (d : J.Drawn x t) : x ≠ sid := fun c => by have := d.2; rw [c, e.was] at this; cases this
theorem keeps {x t} (d : J.Drawn x t) : J'.Drawn x t := ⟨d.1.imp fun _ => e.named _ _, by rw [e.drawn x (e.ne d)]; exact d.2⟩
theorem back' {x t} (n : x ≠ sid) (d : J'.Drawn x t) : J.Drawn x t :=
  ⟨d.1.imp fun _ h => (e.back x n).symm.trans h, by rw [← e.drawn x n]; exact d.2⟩
theorem lead {a : Place} (n : a.sid ≠ sid) : lead bad J'.b a = lead bad J.b a := by simp only [Middle.lead, e.drawn _ n]
theorem pub {x t} (d : J.Drawn x t) : J'.pub g bad x t = J.pub g bad x t := by
  unfold Joint.pub; rw [e.lead (a := ⟨x, t, none, []⟩) (e.ne d)]
theorem kept (F : J.Inv g bad Q s) (o) (h : J.p.Kept o) : J'.p.Kept o := h.imp fun _ q =>
  (e.p.2.2.2 o fun c => by rw [c, (F.started.fresh sid e.was).1] at q; cases q).1.trans q
theorem asked {a} (h : J.Asked g bad a) : J'.Asked g bad a ∧ (J'.Cancels g bad a ↔ J.Cancels g bad a) := by
  have c : truthCheck g J'.u a = truthCheck g J.u a := by
    simp only [truthCheck, (e.u _ (e.ne h.1)).1, (e.u _ (e.ne h.1)).2.1, e.s]
  exact ⟨⟨e.keeps h.1, e.B ▸ h.2.1, by rw [e.n.2.2.1, c]; exact h.2.2⟩, by simp only [Joint.Cancels, e.B, c]⟩
theorem passed (a) (h : J.Passed g bad a) : J'.Passed g bad a := ⟨(e.asked h.1).1, (e.asked h.1).2.2 h.2⟩
theorem challenge {a : Place} (n : a.sid ≠ sid) : challenge g bad J'.b a = challenge g bad J.b a := by
  funext k msg W; simp only [Middle.challenge, e.lead n]
theorem truth (F : J.Inv g bad Q s) {a : Place} (d : J.Drawn a.sid a.task) (q : a.attempt.isSome → a.task.receivers = none) :
    truth g bad J'.u J'.b J'.B a = truth g bad J.u J.b J.B a := by
  have n := e.ne d
  have old o h (c : (∃ S c, a.task = .reshare o h S c) ∨ ∃ S k, a.task = .batch o h S k) : J'.u.keying o = J.u.keying o := by
    obtain ⟨_, k⟩ := (F.started.old _ _ d o h c).2.2
    exact (e.u o fun c => by rw [c, (F.started.fresh sid e.was).1] at k; cases k).1
  obtain ⟨x, t, att, L⟩ := a
  unfold Middle.truth
  simp only [e.lead (a := ⟨x, t, att, L⟩) n, e.challenge (a := ⟨x, t, att, L⟩) n, (e.u x n).1, (e.u x n).2.1, (e.u x n).2.2, e.s, e.B]
  cases t with
  | keygen c =>
    obtain rfl : att = none := by cases att; exacts [rfl, nomatch q rfl]
    have gen : (Task.keygen c).gen = true := rfl
    simp only [gen, if_true]
    split <;> first | contradiction | rfl
  | reshare o h S c => simp only [Task.old, Option.getD, old o h (.inl ⟨_, _, rfl⟩)]
  | batch o h S k => simp only [Task.old, Option.getD, old o h (.inr ⟨_, _, rfl⟩)]
theorem grows (F : J.Inv g bad Q s) (i) : J.Grows g bad i J' :=
  ⟨e.named, fun x f h => (e.drawn x fun c => by rw [c, e.was] at h; cases h).trans h, e.passed, e.kept F,
    fun _ h => e.p.1.trans h, fun _ _ _ => by rw [e.B]⟩
/-- The facts last, if they hold for the session and for the counts. -/
theorem inv (F : J.Inv g bad Q s) (st : J'.Started bad Q s) (keyed : ∀ t, J'.Drawn sid t → t.receivers.isSome → J'.Keyed g bad sid t)
    (batched : ∀ old h S k, J'.Drawn sid (.batch old h S k) → J'.Batched g bad sid old (.batch old h S k)) : J'.Inv g bad Q s := by
  refine ⟨⟨fun a j h => ?_, fun a j h => ?_, e.B ▸ F.board.once, e.B ▸ F.board.counted, ?_⟩, st, fun x t d r => ?_,
    fun x o h S k d => ?_, fun x k => ?_, fun h => e.p.1.trans (F.unset fun x c n => e.n.2.2.1 ▸ h x c (n.imp fun _ => e.named _ _))⟩
  · exact (F.board.sent a j (e.B ▸ h)).imp_right (And.imp_right fun q =>
      q.mono (fun _ _ => e.keeps) e.passed (fun _ _ => e.pub) (.refl s))
  · exact (F.board.vowed a j (e.B ▸ h)).imp_right (And.imp (fun q => q.mono (fun _ _ => e.keeps) e.passed (.refl s)) (e.B ▸ id))
  · simp only [Joint.Sent, e.B]; exact F.board.path
  · by_cases c : x = sid
    · exact c ▸ keyed t (c ▸ d) r
    · have d' := e.back' c d
      obtain ⟨a, b⟩ := F.keyed x t d' r
      refine ⟨by rw [e.n.2.2.2 x c, e.truth F (a := ⟨x, t, none, []⟩) d' nofun, (e.u x c).1, e.s, a], ?_⟩
      rw [e.n.2.2.1, e.n.1, (e.p.2.2.2 x c).1, (e.u x c).1, e.s, e.p.1]
      refine b.imp_right ?_
      rintro ⟨sd, D, y, db, k, m⟩
      refine ⟨sd, D, y, db, (e.asked k).1, m.imp (mt (e.asked k).2.1) (And.imp_right (Or.imp_right ?_))⟩
      rintro ⟨Xi, bits, t', y', k', m'⟩
      exact ⟨Xi, bits, t', y', (e.asked k').1, fun a b => (m' ((e.asked k').2.1 a) b).imp_left (e.kept F _)⟩
  · by_cases c : x = sid
    · exact c ▸ batched o h S k (c ▸ d)
    · have d' := e.back' c d
      obtain ⟨a, b⟩ := F.batched x o h S k d'
      refine ⟨by rw [e.n.2.2.2 x c, e.truth F (a := ⟨x, _, none, []⟩) d' nofun, a], ?_⟩
      rw [e.n.2.2.1, (e.p.2.2.2 x c).2, e.pub d']
      refine b.imp_right ?_
      rintro ⟨D, dw, k', m⟩
      exact ⟨D, dw, (e.asked k').1, fun a => m ((e.asked k').2.1 a)⟩
  · unfold Joint.Tried
    rw [e.p.2.2.1, e.n.2.1]
    refine (F.tried x k).imp_right ?_
    rintro ⟨t, msg, L, L₀, d, ne, q, h, st, a, b⟩
    have r : t.receivers = none := by
      obtain ⟨t', S, h⟩ := h
      obtain ⟨-, -, d', _, _, _, _, _, _, c, -⟩ := F.board.sent _ _ h
      rw [d.1.unique d'.1, show t' = _ from c]; rfl
    refine ⟨t, msg, L, L₀, e.keeps d, ne, q, by unfold Joint.Sent at h ⊢; rwa [e.B], ?_, fun L' q' n => ?_, b⟩
    · rw [e.challenge (a := ⟨x, t, none, []⟩) (e.ne d)]; exact st
    · rw [e.truth F (a := ⟨x, t, some (k, msg), L'⟩) d fun _ => r]; exact a L' q' n
end Apart

theorem tossed_mono {b b' : Prep} (h : ∀ x k, b.coins.lookup x = some k → b'.coins.lookup x = some k) {x t} (q : b.Tossed x t) :
    b'.Tossed x t := by
  cases t with
  | batch => exact h _ _ q
  | _ => trivial
theorem Joint.Inv.name (F : J.Inv g bad Q s) (sid t N i) :
    ({ J with b := J.b.name Q bad sid t N } : Joint).Inv g bad Q s ∧ J.Grows g bad i { J with b := J.b.name Q bad sid t N } := by
  unfold Prep.name
  dsimp only
  split_ifs with c
  swap; · exact ⟨F, fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ _ _ => rfl⟩
  obtain ⟨fresh, fit, cap, tos⟩ := c
  have was : J.b.drawn sid = none := by
    by_contra n
    obtain ⟨_, _, h⟩ := F.started.drawn sid (Option.isSome_iff_ne_none.2 n)
    rw [fresh] at h; cases h
  generalize hJ : Joint.mk .. = J'
  have e : Apart J J' sid := hJ ▸ ⟨was, fun x y h => (update_of_ne (fun c => by rw [c, fresh] at h; cases h) ..).trans h,
    fun x n => update_of_ne n .., fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, fun _ _ => rfl⟩,
    ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩⟩
  have split {x t'} (h : J'.Named x t') : (x = sid ∧ t' = t) ∨ J.Named x t' := by
    by_cases c : x = sid
    · subst c hJ; obtain ⟨N', h⟩ := h
      exact .inl ⟨rfl, congrArg Prod.fst (Option.some.inj (h.symm.trans (update_self ..)))⟩
    · exact .inr (h.imp fun _ q => (e.back x c).symm.trans q)
  have dr : J'.b.drawn = J.b.drawn := hJ ▸ rfl
  have no t' : ¬ J'.Drawn sid t' := fun d => by have := d.2; rw [dr, was] at this; cases this
  have back {x t'} (d : J'.Drawn x t') : J.Drawn x t' := e.back' (fun c => no t' (c ▸ d)) d
  have pp : J'.p = J.p := hJ ▸ rfl
  have nn : J'.n = J.n := hJ ▸ rfl
  have co : J'.b.coins = J.b.coins := hJ ▸ rfl
  have jo : J'.b.joined = J.b.joined := hJ ▸ rfl
  refine ⟨e.inv F ⟨fun x t' h => (split h).elim (fun q => q.2 ▸ fit) (F.started.fit x t'),
    fun x h => (F.started.drawn x (dr ▸ h)).imp fun _ q => q.imp fun _ => e.named _ _, dr ▸ F.started.pub, fun x x' c c' h h' => ?_,
    fun z x c h => ?_, fun h => ?_, pp ▸ F.started.began, ?_, fun x t' d => pp ▸ F.started.old x t' (back d),
    pp ▸ nn ▸ dr ▸ F.started.fresh, fun m hm => ?_, pp ▸ F.started.opened, F.started.cap,
    (congrArg Public.coins pp).trans (F.started.coins.trans co.symm), fun x t' h => tossed_mono (b := J.b) (fun _ _ q => co ▸ q)
      ((split h).elim (fun q => q.1 ▸ q.2 ▸ tos) (F.started.tossed x t')), by rw [pp, jo]; exact F.started.joined⟩ (fun _ d => absurd d (no _)) fun _ _ _ _ d => absurd d (no _), e.grows F i⟩
  · have one {y c''} (q : t = .keygen c'') {c₁} (h : J.Named y (.keygen c₁)) : False := by
      subst q; exact F.started.made (by have := cap.1; simp only [Prod.fst_add] at this; omega) _ _ h
    rcases split h with ⟨rfl, q⟩ | h <;> rcases split h' with ⟨r, q'⟩ | h'
    exacts [r.symm, (one q.symm h').elim, (one q'.symm h).elim, F.started.one _ _ _ _ h h']
  · subst hJ
    rcases split h with ⟨-, rfl⟩ | h
    · simp at z
    · exact F.started.made (by simp only [Prod.fst_add] at z; omega) _ _ h
  · obtain ⟨x, c, d⟩ := F.started.gen (pp ▸ h); exact ⟨x, c, e.keeps d⟩
  · obtain ⟨R, Z, a, b1, b2, -, -⟩ := F.started.room
    have c1 := cap.2.1; have c2 := cap.2.2
    have hR := card_insert_le sid R; have hZ := card_insert_le sid Z
    rw [pp, dr]
    cases t with
    | keygen c =>
      refine ⟨R, Z, fun x t' h => (split h).elim (fun q => .inr (q.2 ▸ ⟨fun _ => .inl rfl, nofun⟩)) (a x t'), ?_⟩
      subst hJ; simp at c1 c2 ⊢; omega
    | reshare o h S c =>
      refine ⟨insert sid R, Z, fun x t' h => (split h).elim (fun q => .inr (q.2 ▸ q.1 ▸ ⟨fun _ => .inr (mem_insert_self ..), nofun⟩))
        fun h => (a x t' h).imp_right (And.imp_left fun q r => (q r).imp_right mem_insert_of_mem), ?_⟩
      subst hJ; simp at c1 c2 ⊢; omega
    | batch o h S k =>
      refine ⟨R, insert sid Z, fun x t' h => (split h).elim (fun q => .inr (q.2 ▸ q.1 ▸ ⟨nofun, fun _ => mem_insert_self ..⟩))
        fun h => (a x t' h).imp_right (And.imp_right fun q r => mem_insert_of_mem (q r)), ?_⟩
      subst hJ; simp at c1 c2 ⊢; omega
  · obtain ⟨x, o, h, S, z, k, d, a⟩ := F.started.signed m (pp ▸ hm); exact ⟨x, o, h, S, z, k, e.keeps d, a⟩
/-- The draw of a coin keeps the facts. -/
theorem Joint.Inv.toss (F : J.Inv g bad Q s) (sid k i) :
    (⟨J.b.toss sid k, J.n, J.B, J.p.toss sid k, J.u⟩ : Joint).Inv g bad Q s ∧
      J.Grows g bad i ⟨J.b.toss sid k, J.n, J.B, J.p.toss sid k, J.u⟩ :=
  ⟨⟨{ F.board with }, { F.started with
      coins := congrArg (· ++ [(sid, k)]) F.started.coins
      tossed := fun x t h => tossed_mono (b := J.b) (fun _ _ q => by rw [Prep.toss, List.lookup_append, q]; rfl) (F.started.tossed x t h) },
    fun a t d r => ⟨(F.keyed a t d r).1, (F.keyed a t d r).2⟩, fun a o h S z d => ⟨(F.batched a o h S z d).1, (F.batched a o h S z d).2⟩,
    F.tried, F.unset⟩, ⟨fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ _ _ => rfl⟩⟩
/-- A join on a kept key keeps the facts. -/
theorem Joint.Inv.join (F : J.Inv g bad Q s) (key : J.p.key.isSome) (sid i) :
    ({ J with b := J.b.join sid } : Joint).Inv g bad Q s ∧ J.Grows g bad i { J with b := J.b.join sid } :=
  ⟨⟨{ F.board with }, { F.started with joined := fun _ _ => key },
    fun a t d r => ⟨(F.keyed a t d r).1, (F.keyed a t d r).2⟩, fun a o h S z d => ⟨(F.batched a o h S z d).1, (F.batched a o h S z d).2⟩,
    F.tried, F.unset⟩, ⟨fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ _ _ => rfl⟩⟩
end Block.Middle.OnCore
