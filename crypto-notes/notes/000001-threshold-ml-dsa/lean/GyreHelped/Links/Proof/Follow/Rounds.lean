import GyreHelped.Links.Proof.Follow.RoundsBase
/-! # The three rounds of signing keep the relation -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open scoped BigOperators
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ} {s t : State p L}

theorem Calm.up {T} {w' : St p L κ} (k : Calm T w w') {r a} (h : w.Up r a) : w'.Up r a := by
  unfold St.Up at *; rw [k.ends]; exact h
section Pads
variable (O : Ops X) (F : Facts X) (hw : Wire X w) {r : Run p} {j : Fin p.N} {S : Finset (Fin p.N)} {d : Digest}
  (up : w.Up r (.inr j)) (hj : j ∈ S \ p.Cs)
include O F hw up hj
theorem pad1_sim {m : Bare.D1 (Name p)} (e : w.c.get d = some (.d1 m)) (hr : m.1.1.rid.run = r) :
    X.Sim (pad (fun _ => True) j S fun i out => use r (.inr j) (.inr i) out (.pad1 d))
      (pad Role.Bad j S fun i out => use r (.inr j) (.inr i) out (.pad1 d)) w fun z z' w' =>
      z = shareOut (S \ p.Cs) (X.g (.inr (.pads1 m))) j + z' ∧ Wire X w' ∧ Calm ∅ w w' :=
  pad_sim _ hw hj (fun w' i out h c => O.useBad w' r _ _ out _ h c) fun w' i out h k c =>
    (O.useGood w' r _ (.inr i) out (.pad1 d) h (k.up up) c (by simp [Core.runIn, k.le.get _ _ e, Meaning.run, hr])).mono
      fun u _ _ x => ⟨by
        cases out
        · exact x.1 ⟨.pad1 m i j, rfl⟩ (by simp [Core.value, k.le.get _ _ e, hr, (F.holder i).1, (F.holder j).1])
        · exact x.1 ⟨.pad1 m j i, rfl⟩ (by simp [Core.value, k.le.get _ _ e, hr, (F.holder i).1, (F.holder j).1]), x.2⟩
theorem pad2_sim {m : Bare.D2 (Name p)} (e : w.c.get d = some (.d2 m)) (hr : m.1.1.rid.run = r) :
    X.Sim (pad (fun _ => True) j S fun i out => use r (.inr j) (.inr i) out (.pad2 d))
      (pad Role.Bad j S fun i out => use r (.inr j) (.inr i) out (.pad2 d)) w fun z z' w' =>
      z = shareOut (S \ p.Cs) (X.g (.inr (.pads2 m))) j + z' ∧ Wire X w' ∧ Calm ∅ w w' :=
  pad_sim _ hw hj (fun w' i out h c => O.useBad w' r _ _ out _ h c) fun w' i out h k c =>
    (O.useGood w' r _ (.inr i) out (.pad2 d) h (k.up up) c (by simp [Core.runIn, k.le.get _ _ e, Meaning.run, hr])).mono
      fun u _ _ x => ⟨by
        cases out
        · exact x.1 ⟨.pad2 m i j, rfl⟩ (by simp [Core.value, k.le.get _ _ e, hr, (F.holder i).1, (F.holder j).1])
        · exact x.1 ⟨.pad2 m j i, rfl⟩ (by simp [Core.value, k.le.get _ _ e, hr, (F.holder i).1, (F.holder j).1]), x.2⟩
theorem pad3_sim {m : Bare.D3 (Name p)} (e : w.c.get d = some (.d3 m)) (hr : m.1.1.rid.run = r) :
    X.Sim (pad (fun _ => True) j S fun i out => use r (.inr j) (.inr i) out (.pad3 d))
      (pad Role.Bad j S fun i out => use r (.inr j) (.inr i) out (.pad3 d)) w fun z z' w' =>
      z = shareOut (S \ p.Cs) (X.g (.inr (.pads3 m))) j + z' ∧ Wire X w' ∧ Calm ∅ w w' :=
  pad_sim _ hw hj (fun w' i out h c => O.useBad w' r _ _ out _ h c) fun w' i out h k c =>
    (O.useGood w' r _ (.inr i) out (.pad3 d) h (k.up up) c (by simp [Core.runIn, k.le.get _ _ e, Meaning.run, hr])).mono
      fun u _ _ x => ⟨by
        cases out
        · exact x.1 ⟨.pad3 m i j, rfl⟩ (by simp [Core.value, k.le.get _ _ e, hr, (F.holder i).1, (F.holder j).1])
        · exact x.1 ⟨.pad3 m j i, rfl⟩ (by simp [Core.value, k.le.get _ _ e, hr, (F.holder i).1, (F.holder j).1]), x.2⟩
end Pads

theorem Rel.quiet (F : Facts X) (h : Rel X w s t) {w' : St p L κ} (hw : Wire X w') (k : Calm ∅ w w') : Rel X w' s t :=
  F.calm w w' s t ∅ h hw k fun _ _ _ _ e => e.elim
theorem Took.up (F : Facts X) (h : Rel X w s t) {a y D lb} (k : Took X w s a y D lb) : w.Up y.run (.inr a.1) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 k.key
  rw [k.run]; exact ((F.holderKey w s t a.1 a.2.1 h).2.1 x hx).2.2.1
theorem upd_two {α β γ : Type} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (a : α) (b : β) (v : γ) (a' : α) (b' : β) :
    update f a (update (f a) b v) a' b' = if a' = a ∧ b' = b then v else f a' b' := by
  by_cases h : a' = a
  · subst h; by_cases h' : b' = b
    · subst h'; simp
    · simp [h']
  · simp [h]
/-- The records of rounds after one entry is set on both sides. -/
theorem Rel.setOne (h : Rel X w s t) {a y D lb} (k : Took X w s a y D lb) {γ : Type} {f : Name p → Fin p.N → γ}
    {f' : Attempt p → γ} (v : γ) {y' : Take p L} (hy : y' ∈ s.takes) {lb'} (hl : lb' ∈ w.c.label y'.lab) {g l}
    (e : f (lb', g, l) y'.i = f' (y'.i, y'.run, y'.lab, g, l)) :
    update f (lb, a.2.2.2) (update (f (lb, a.2.2.2)) a.1 v) (lb', g, l) y'.i = update f' a v (y'.i, y'.run, y'.lab, g, l) := by
  rw [upd_two, update_apply]
  exact if_congr (h.same k hy hl g l) rfl e
theorem Took.here (h : Rel X w s t) {a y D lb} (k : Took X w s a y D lb) : w.I.msg1 (lb, a.2.2.2) a.1 = s.msg1 a ∧
    w.I.e2 (lb, a.2.2.2) a.1 = s.e2 a ∧ w.I.v3 (lb, a.2.2.2) a.1 = s.v3 a := by
  have := h.rounds y k.mem lb k.tie.label a.2.2.2.1 a.2.2.2.2
  rwa [k.i, k.run, k.lab] at this

theorem moves_round1 (O : Ops X) (F : Facts X) (a : Attempt p) (msg : Bytes) : Moves X (.round1 a msg) := fun w s t h => by
  simp only [answerWith, h.shadow.took, h.shadow.msg1]
  cases e : s.took a with
  | none => exact .pure fun _ => ⟨rfl, h⟩
  | some y =>
  obtain ⟨y, D⟩ := y
  refine .ite Iff.rfl (fun hm => ?_) fun _ => .pure fun _ => ⟨rfl, h⟩
  refine (O.hash w _ h.wire).bind fun d d' w₁ ⟨e1, e2, hd, hw, k⟩ => ?_
  obtain rfl : d = d' := e1.trans e2.symm
  have h₁ := h.quiet F hw k
  obtain ⟨lb, tk⟩ := h₁.took F e
  have hl : w₁.c.label a.2.2.1 = some lb := tk.lab ▸ tk.tie.label
  have gd : w₁.c.get d = some (.d1 ((lb, a.2.2.2), msg)) := by
    rw [e1, hw.current _ hd]; simp [Core.meaning, tk.tie.label]
  have hI : X.ideal (.round1 (lb, a.2.2.2) a.1 msg) w₁.I = (some ((y.share a).2.2.1 +
      shareOut (y.rq.signers \ p.Cs) (X.g (.inr (.pads1 ((lb, a.2.2.2), msg)))) a.1), { w₁.I with
        msg1 := update w₁.I.msg1 (lb, a.2.2.2) (update (w₁.I.msg1 (lb, a.2.2.2)) a.1 (some msg)) }) := by
    simp only [Ctx.ideal, answerD, answer, Engine.answerWith, tk.took, tk.pub, (tk.here h₁).1, hm, tk.honest, not_false_eq_true, and_self,
      if_true, via_bind, via_pure, eval_bind, eval_pure, tk.share, ← tk.tie.signers]
    rfl
  refine (O.told w₁ (.round1 a msg _) (.round1 a msg _) hw trivial trivial).bind fun v v' w₂ ⟨e3, e4, e5, hw₂⟩ => ?_
  have hh : X.heard w₁.c (.round1 a msg (y.face.share a).2.2.1) w₁.I =
      ((X.ideal (.round1 (lb, a.2.2.2) a.1 msg) w₁.I).1.getD 0, (X.ideal (.round1 (lb, a.2.2.2) a.1 msg) w₁.I).2) := by
    simp only [Ctx.heard, hear, hl, Option.elim, eval_serve, move, exec_map, exec_call, low]; rfl
  rw [hh] at e4 e5
  have hs := (F.step _ (.round1 (lb, a.2.2.2) a.1 msg) h₁.reached).1
  rw [hI] at e4 e5 hs
  dsimp only at e4 e5 hs
  subst e5
  have e0 : s.e2 a = none := by
    by_contra x; have := h.order.1 a (.inl (Option.ne_none_iff_isSome.1 x)); rw [hm] at this; cases this
  have h₂ := h₁.round F (m' := update s.msg1 a (some msg)) (e' := s.e2) (v' := s.v3) (ch := update s.chain a d) _ rfl hs hw₂
    (fun y' hy lb' hl' g l => let z := h₁.rounds y' hy lb' hl' g l; ⟨h₁.setOne tk _ hy hl' z.1, z.2⟩)
    (fun b x hx => by
      by_cases ab : b = a
      · subst ab; simp only [update_self, Option.some.injEq] at hx ⊢; subst hx; exact ⟨lb, hl, by rw [e0, gd]; rfl⟩
      · simp only [update_of_ne ab] at hx ⊢; exact h₁.chain b x hx)
    (fun b hb => by
      by_cases ab : b = a
      · rw [ab, e]; rfl
      · rw [update_of_ne ab] at hb; exact h.begun b hb)
    ⟨fun b hb => by
      by_cases ab : b = a
      · simp [ab]
      · rw [update_of_ne ab]; exact h.order.1 b hb,
    fun b j hb => by
      rw [upd_two]; split
      · rfl
      · exact h₁.order.2 b j hb⟩
  dsimp only [Take.face]
  have ps := pad1_sim O F hw₂ (tk.up F h₁) (mem_sdiff.2 ⟨tk.signer, tk.honest⟩) gd (tk.tie.run)
  refine Ctx.Sim.bind ps ?_
  refine fun z z' w₃ ⟨e6, hw₃, k₃⟩ => .pure fun _ => ⟨?_, ?_⟩
  · simp only [e3, e4, e6, Signal.own, Option.getD_some, add_assoc]
  · simpa only [h.shadow.e2, h.shadow.v3, h.shadow.chain] using h₂.quiet F hw₃ k₃

/-- The message digest under a fixed hash. -/
def muOf (H : Bytes → Out) (k : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H k.encode) ++ msg))
theorem digest_pure {Q : Type} {R : Q → Type} (H : Bytes → Out) (k : PK) (msg : Bytes) :
    digest (fun x => (pure (H x) : Prog Q R Out)) k msg = pure (muOf H k msg) := rfl
/-- Both keys of a holder that has one. -/
theorem Took.keys (F : Facts X) (h : Rel X w s t) {a y D lb} (k : Took X w s a y D lb) : ∃ kid key key' rho tt,
    s.holderKey X.E X.sl a.1 a.2.1 = some (kid, key, rho, tt) ∧ t.holderKey X.E X.sl a.1 a.2.1 = some (kid, key', rho, tt) := by
  obtain ⟨⟨kid, key, rho, tt⟩, hx⟩ := Option.isSome_iff_exists.1 k.key
  have := (F.holderKey w s t a.1 a.2.1 h).1
  rw [hx] at this
  obtain ⟨⟨kid', key', rho', tt'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 this
  simp only [Stored.bare, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl, rfl⟩ := e2
  exact ⟨_, _, _, _, _, hx, e1⟩

theorem moves_round2 (O : Ops X) (F : Facts X) (a : Attempt p) (e : Fin 308 → Fq) : Moves X (.round2 a e) := fun w s t h => by
  simp only [answerWith, h.shadow.took, h.shadow.msg1, h.shadow.e2, h.shadow.chain]
  cases et : s.took a with
  | none => exact .pure fun _ => ⟨rfl, h⟩
  | some y =>
  obtain ⟨y, D⟩ := y
  cases hm : s.msg1 a with
  | none => exact .pure fun _ => ⟨rfl, h⟩
  | some msg =>
  obtain ⟨lb₀, tk₀⟩ := h.took F et
  obtain ⟨kid, key, key', rho, tt, k1, k2⟩ := tk₀.keys F h
  simp only [k1, k2, Option.map_some, digest_pure, pure_bind]
  refine .ite Iff.rfl (fun he => ?_) fun _ => .pure fun _ => ⟨rfl, h⟩
  refine (O.hash w _ h.wire).bind fun d d' w₁ ⟨e1, e2, hd, hw, k⟩ => ?_
  obtain rfl : d = d' := e1.trans e2.symm
  have h₁ := h.quiet F hw k
  obtain ⟨lb, tk⟩ := h₁.took F et
  have hl : w₁.c.label a.2.2.1 = some lb := tk.lab ▸ tk.tie.label
  have gd : w₁.c.get d = some (.d2 ((lb, a.2.2.2), msg, e)) := by
    obtain ⟨lb', l1, l2⟩ := h₁.chain a msg hm
    obtain rfl : lb = lb' := Option.some.inj (hl.symm.trans l1)
    rw [e1, hw.current _ hd]; simp [Core.meaning, l2, he]
  have hk : holderKey X.E X.sl X.ω w₁.I a.1 lb.rid.run = some (key, rho, tt) := by
    rw [tk.tie.run, tk.run]; exact ((F.holderKey w₁ s t a.1 a.2.1 h₁).2.1 _ k1).1
  let c := Wrapped.chal X.H (muOf X.H (PK.of (rho, X.E rho) tt) msg) (Layer.highOfPacked D e)
  let u := Layer.weight y.rq.signers a.1 • key.1
  have hI : X.ideal (.round2 (lb, a.2.2.2) a.1 e) w₁.I = (some (((y.share a).1 + 8 • scale c u,
      (y.share a).2.1 + 16 • (X.E rho).app (scale c u)) +
      shareOut (y.rq.signers \ p.Cs) (X.g (.inr (.pads2 ((lb, a.2.2.2), msg, e)))) a.1), { w₁.I with
        e2 := update w₁.I.e2 (lb, a.2.2.2) (update (w₁.I.e2 (lb, a.2.2.2)) a.1 (some e)) }) := by
    simp only [Ctx.ideal, answerD, answer, Engine.answerWith, tk.took, tk.pub, (tk.here h₁).1, (tk.here h₁).2.1, hm, he, hk,
      if_true, digest_pure, pure_bind, via_bind, via_pure, eval_bind, eval_pure, tk.share, c, u, ← tk.tie.signers]
    rfl
  refine (O.told w₁ (.round2 a e _) (.round2 a e _) hw trivial trivial).bind fun v v' w₂ ⟨e3, e4, e5, hw₂⟩ => ?_
  have hh (own) : X.heard w₁.c (.round2 a e own) w₁.I =
      ((X.ideal (.round2 (lb, a.2.2.2) a.1 e) w₁.I).1.getD 0, (X.ideal (.round2 (lb, a.2.2.2) a.1 e) w₁.I).2) := by
    simp only [Ctx.heard, hear, hl, Option.elim, eval_serve, move, exec_map, exec_call, low]; rfl
  rw [hh] at e4 e5
  have hs := (F.step _ (.round2 (lb, a.2.2.2) a.1 e) h₁.reached).1
  rw [hI] at e4 e5 hs
  dsimp only at e4 e5 hs
  subst e5
  have h₂ := h₁.round F (m' := s.msg1) (e' := update s.e2 a (some e)) (v' := s.v3) (ch := update s.chain a d) _ rfl hs hw₂
    (fun y' hy lb' hl' g l => let z := h₁.rounds y' hy lb' hl' g l; ⟨z.1, h₁.setOne tk _ hy hl' z.2.1, z.2.2⟩)
    (fun b x hx => by
      by_cases ab : b = a
      · subst ab; rw [hm] at hx; cases hx; simp only [update_self]; exact ⟨lb, hl, by rw [gd]; rfl⟩
      · simp only [update_of_ne ab]; exact h₁.chain b x hx)
    h.begun
    ⟨fun b hb => by
      by_cases ab : b = a
      · simp [ab, hm]
      · rw [update_of_ne ab] at hb; exact h.order.1 b hb,
    fun b j hb => by
      rw [upd_two] at hb; split at hb
      · rename_i x; rw [x.1, x.2, (tk.here h₁).1, hm]; rfl
      · exact h₁.order.2 b j hb⟩
  dsimp only [Take.face]
  refine Ctx.Sim.bind (pad2_sim O F hw₂ (tk.up F h₁) (mem_sdiff.2 ⟨tk.signer, tk.honest⟩) gd (tk.tie.run)) ?_
  refine fun z z' w₃ ⟨e6, hw₃, k₃⟩ => .pure fun _ => ⟨?_, ?_⟩
  · simp only [e3, e4, e6, Signal.own, Option.getD_some, add_assoc, c, u]
  · simpa only [h.shadow.msg1, h.shadow.v3, h.shadow.chain] using h₂.quiet F hw₃ k₃

/-- Round 3 sets the record of its replies on both sides. -/
theorem Rel.third (F : Facts X) (h : Rel X w s t) {a y D lb} (tk : Took X w s a y D lb) {msg} (hm : s.msg1 a = some msg)
    (x : Vec 5 Fq × Vec 6 Fq) {I'} (e : I' = { w.I with v3 := update w.I.v3 (lb, a.2.2.2) (update (w.I.v3 (lb, a.2.2.2)) a.1 (some x)) })
    (hs : Reached X.H X.E X.sl X.ω I') (hw : Wire X (w.at I')) :
    Rel X (w.at I') { s with v3 := update s.v3 a (some x) } { t with v3 := update s.v3 a (some x) } := by
  have := h.round F (m' := s.msg1) (e' := s.e2) (v' := update s.v3 a (some x)) (ch := s.chain) _ e hs hw
    (fun y' hy lb' hl' g l => let z := h.rounds y' hy lb' hl' g l; ⟨z.1, z.2.1, h.setOne tk _ hy hl' z.2.2⟩) h.chain h.begun
    ⟨fun b hb => by
      by_cases ab : b = a
      · simp [ab, hm]
      · rw [update_of_ne ab] at hb; exact h.order.1 b hb,
    fun b j hb => by
      rw [upd_two] at hb; split at hb
      · rename_i x; rw [x.1, x.2, (tk.here h).1, hm]; rfl
      · exact h.order.2 b j hb⟩
  simpa only [h.shadow.msg1, h.shadow.e2, h.shadow.chain] using this
theorem heard_round3 {c : Core p} {a : Attempt p} {lb} (hl : c.label a.2.2.1 = some lb) (psi psi' own I) :
    X.heard c (.round3 a psi psi' own) I = X.ideal (.round3 (lb, a.2.2.2) a.1 psi psi') I := by
  simp only [Ctx.heard, hear, hl, Option.elim, eval_serve, move, exec_call, low]; rfl

theorem moves_round3 (O : Ops X) (F : Facts X) (a : Attempt p) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : Moves X (.round3 a psi psi') :=
  fun w s t h => by
  simp only [answerWith, h.shadow.took, h.shadow.msg1, h.shadow.e2, h.shadow.v3, h.shadow.chain]
  cases et : s.took a with
  | none => exact .pure fun _ => ⟨rfl, h⟩
  | some y =>
  obtain ⟨y, D⟩ := y
  cases hm : s.msg1 a with
  | none => exact .pure fun _ => ⟨rfl, h⟩
  | some msg =>
  cases he : s.e2 a with
  | none => exact .pure fun _ => ⟨rfl, h⟩
  | some e =>
  obtain ⟨lb₀, tk₀⟩ := h.took F et
  obtain ⟨kid, key, key', rho, tt, k1, k2⟩ := tk₀.keys F h
  simp only [k1, k2, Option.map_some, digest_pure, pure_bind]
  refine .ite Iff.rfl (fun hv => ?_) fun _ => .pure fun _ => ⟨rfl, h⟩
  have hk {w₁ lb} (h₁ : Rel X w₁ s t) (tk : Took X w₁ s a y D lb) :
      holderKey X.E X.sl X.ω w₁.I a.1 lb.rid.run = some (key, rho, tt) := by
    rw [tk.tie.run, tk.run]; exact ((F.holderKey w₁ s t a.1 a.2.1 h₁).2.1 _ k1).1
  refine .ite Iff.rfl (fun hp => ?_) fun hp => ?_
  swap
  · have hI : X.ideal (.round3 (lb₀, a.2.2.2) a.1 psi psi') w.I = (none, { w.I with
        v3 := update w.I.v3 (lb₀, a.2.2.2) (update (w.I.v3 (lb₀, a.2.2.2)) a.1 (some (psi, psi'))) }) := by
      simp only [Ctx.ideal, answerD, tk₀.took, tk₀.pub, (tk₀.here h).1, (tk₀.here h).2.1, (tk₀.here h).2.2, hm, he, hv, hk h tk₀,
        if_true, digest_pure, pure_bind, if_neg hp, eval_pure]
    refine .map ((O.told w (.round3 a psi psi' none) (.round3 a psi psi' none) h.wire trivial trivial).mono
      fun v v' w₂ ⟨e3, e4, e5, hw₂⟩ => ?_)
    have hs := (F.step _ (.round3 (lb₀, a.2.2.2) a.1 psi psi') h.reached).1
    rw [heard_round3 (tk₀.lab ▸ tk₀.tie.label)] at e4 e5
    rw [hI] at e4 e5 hs
    subst e5
    refine ⟨e3.trans e4.symm, ?_⟩
    simpa only [h.shadow.msg1, h.shadow.e2, h.shadow.chain] using h.third F tk₀ hm (psi, psi') rfl hs hw₂
  refine (O.hash w _ h.wire).bind fun d d' w₁ ⟨e1, e2, hd, hw, k⟩ => ?_
  obtain rfl : d = d' := e1.trans e2.symm
  have h₁ := h.quiet F hw k
  obtain ⟨lb, tk⟩ := h₁.took F et
  have hl : w₁.c.label a.2.2.1 = some lb := tk.lab ▸ tk.tie.label
  have gd : w₁.c.get d = some (.d3 ((lb, a.2.2.2), msg, e, psi, psi')) := by
    obtain ⟨lb', l1, l2⟩ := h₁.chain a msg hm
    obtain rfl : lb = lb' := Option.some.inj (hl.symm.trans l1)
    rw [e1, hw.current _ hd]; simp [Core.meaning, l2, he]
  let c := Wrapped.chal X.H (muOf X.H (PK.of (rho, X.E rho) tt) msg) (Layer.highOfPacked D e)
  let g : L.F := X.g (.inr (.draw ((lb, a.2.2.2), msg, e, psi, psi') a.1))
  let own : Layer.Third L p.N := ((y.share a).2.2.2.1 + X.g (.inr (.g (((lb, a.2.2.2), msg, e, psi, psi'), a.1, g))),
    Layer.lockOf L y.rq.signers a.1 (y.share a) key (X.ω.key a.2.1 a.1) g c tt (L.pack (e, psi, psi')))
  rw [if_neg (show ¬ Role.Bad (p := p) (.inr a.1) from tk.honest), if_pos trivial]
  refine Ctx.Sim.left (O.useGood w₁ y.run (.inr a.1) (.inr a.1) true (.draw d) hw (tk.up F h₁) tk.honest
    (by simp [Core.runIn, gd, Meaning.run, tk.tie.run])) fun g' w₀ ⟨x1, hw₀, k₀⟩ => ?_
  obtain rfl : g' = g := x1 ⟨.draw ((lb, a.2.2.2), msg, e, psi, psi') a.1, rfl⟩
    (by simp [Core.value, gd, tk.tie.run, (F.holder a.1).1])
  refine Ctx.Sim.left (O.lockLeft w₀ d a.1 g hw₀) fun m w₂ ⟨x2, hw₂, k₃⟩ => ?_
  have k₂ := k₀.trans k₃
  rw [x2 (((lb, a.2.2.2), msg, e, psi, psi'), a.1, g) (by simp [Core.lock, k₀.le.get _ _ gd]),
    ((F.holderKey w s t a.1 a.2.1 h).2.1 _ k1).2.2.2.2]
  have h₂ := h₁.quiet F hw₂ k₂
  obtain ⟨lb', tk'⟩ := h₂.took F et
  obtain rfl : lb = lb' := Option.some.inj ((k₂.le.label tk.tie.label).symm.trans tk'.tie.label)
  have hI : X.ideal (.round3 (lb, a.2.2.2) a.1 psi psi') w₂.I = (some (own +
      shareOut (y.rq.signers \ p.Cs) (X.g (.inr (.pads3 ((lb, a.2.2.2), msg, e, psi, psi')))) a.1), { w₂.I with
        v3 := update w₂.I.v3 (lb, a.2.2.2) (update (w₂.I.v3 (lb, a.2.2.2)) a.1 (some (psi, psi'))) }) := by
    simp only [Ctx.ideal, answerD, tk'.took, tk'.pub, (tk'.here h₂).1, (tk'.here h₂).2.1, (tk'.here h₂).2.2, hm, he, hv, hk h₂ tk',
      if_true, digest_pure, pure_bind, if_pos hp, eval_bind, eval_pure, tk'.share, own, g, c, ← tk'.tie.signers]
    rw [tk'.tie.run, tk'.run]
    rfl
  refine (O.told w₂ (.round3 a psi psi' _) (.round3 a psi psi' _) hw₂ trivial trivial).bind fun v v' w₃ ⟨e3, e4, e5, hw₃⟩ => ?_
  have hs := (F.step _ (.round3 (lb, a.2.2.2) a.1 psi psi') h₂.reached).1
  rw [heard_round3 (tk'.lab ▸ tk'.tie.label)] at e4 e5
  rw [hI] at e4 e5 hs
  dsimp only at e4 e5 hs
  subst e5
  have h₃ := h₂.third F tk' hm (psi, psi') rfl hs hw₃
  dsimp only [Take.face]
  refine Ctx.Sim.bind (pad3_sim O F hw₃ (tk'.up F h₂) (mem_sdiff.2 ⟨tk.signer, tk.honest⟩) (k₂.le.get _ _ gd) (tk.tie.run)) ?_
  refine fun z z' w₄ ⟨e6, hw₄, k₄⟩ => .pure fun _ => ⟨?_, ?_⟩
  · simp only [e3, e4, e6, Signal.own, Option.map_some, add_assoc, own, c]
  · simpa only [h.shadow.msg1, h.shadow.e2, h.shadow.chain] using h₃.quiet F hw₄ k₄
end GyreHelped.Links
