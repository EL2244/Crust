import Freshet.Dealing.Proof.LazyViews.Steps
/-! # The moves that draw no hidden value at a target

A call of an oracle, a corrupt dealer's submission, a signature under an identity key, an honest deal and the taking of a
corrupt dealer's submission run the same program on both sides, on equal tables. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {σ : Joint G} {κ : Fin G.U} {l : Party G}

/-! ## Calls -/
theorem both_read_some (hG : G.Valid) (h : Rel κ σ) (z : Point G) (hz : isCoins z = false) :
    Both a σ (lRead z >>= fun v => pure (some v)) (ask z >>= fun v => pure (some v)) (Good κ) := by
  refine (both_read hG h.link (fun _ => id) z hz).bind ?_
  rintro x _ σ' ⟨rfl, k, r, -⟩
  exact Both.pure (.inr ⟨rfl, r.rel h k⟩)
theorem callStep (hG : G.Fit) (z : Point G) : MoveStep (.call z) := by
  intro τ a sk σ h _
  cases z with
  | coins κ i => exact Both.pure (x := none) (y := none) (.inr ⟨rfl, h⟩)
  | salt κ i l =>
    by_cases hc : i ∈ G.C ∨ l ∈ G.C
    · have e1 : lHost a sk (.call (.salt κ i l)) = (lRead (.salt κ i l) >>= fun v => pure (some v) : LM G _) := by
        funext st; simp only [lHost, if_pos hc]; rfl
      have e2 : simHost a sk (.call (.salt κ i l)) = (ask (.salt κ i l) >>= fun v => pure (some v) : SM G _) := by
        funext st; simp only [simHost, if_pos hc]; rfl
      rw [e1, e2]; exact both_read_some hG.1 h _ rfl
    · have e1 : lHost a sk (.call (.salt κ i l)) = (pure none : LM G _) := by
        funext st; simp only [lHost, if_neg hc]; rfl
      have e2 : simHost a sk (.call (.salt κ i l)) = (pure none : SM G _) := by
        funext st; simp only [simHost, if_neg hc]; rfl
      rw [e1, e2]; exact Both.pure (.inr ⟨rfl, h⟩)
  | h x => exact both_read_some hG.1 h (.h x) rfl
  | g y => exact both_read_some hG.1 h (.g y) rfl
  | commit e op => exact both_read_some hG.1 h (.commit e op) rfl
  | draw e op => exact both_read_some hG.1 h (.draw e op) rfl
  | list κ i u b => exact both_read_some hG.1 h (.list κ i u b) rfl
  | root κ i l s u w => exact both_read_some hG.1 h (.root κ i l s u w) rfl
  | header κ i c b l r => exact both_read_some hG.1 h (.header κ i c b l r) rfl
  | weights κ i hd => exact both_read_some hG.1 h (.weights κ i hd) rfl
  | tab κ π k => exact both_read_some hG.1 h (.tab κ π k) rfl

/-! ## Submissions -/
theorem submitStep (hG : G.Fit) (κ : Fin G.U) (i : Party G) (sub : Submission G) : MoveStep (.submit κ i sub) := by
  intro τ a sk σ h _
  unfold Both runL runR
  by_cases hc : i ∈ G.C
  · simp only [StateT.run, lHost, simHost, if_pos hc]
    refine Cpl.pure (.inr ⟨rfl, ?_⟩)
    have I := h.link.inv
    exact h.setS (s := { σ.L.s with sub := update σ.L.s.sub κ (update (σ.L.s.sub κ) i (some sub)) })
      (s' := { σ.R.l.s with sub := update σ.R.l.s.sub κ (update (σ.R.l.s.sub κ) i (some sub)) }) (VS := σ.VS)
      (h.link.setS_plain hG.1 ⟨h.link.same.dealt, by rw [h.link.same.sub], h.link.same.vouched, h.link.same.proc⟩
        (fun _ e => by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)) ⟨I.sentDealt, I.gotH, I.dealOk, I.planOk, I.tableOk, I.v3Keys⟩ (fun _ => rfl) (fun _ _ e => e)
        (fun _ _ _ => rfl) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
        (h.link.votes.setS _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl))
  · simp only [StateT.run, lHost, simHost, if_neg hc]
    exact Cpl.pure (.inr ⟨rfl, h⟩)

/-! ## Signatures -/
section Sign
variable {α : Type} (p : P α)
theorem calls_viaH : (p.via fun x => read (G := G) (.h x)).Calls isCoins 0 := by
  induction p with
  | ret x => trivial
  | draw μ k ih => exact ih
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem lRun_viaH (st : LState G) :
    lRun (p.via fun x => read (.h x)) st = (·, st) <$> p.via fun x => read (.h x) := by
  unfold lRun
  rw [serve_via, ← serve_still]
  congr 1; funext x s
  exact (serve_call _ _ _).trans (if_neg id)
theorem runO_viaH (sm : Sim G) :
    runO (p.via fun x => read (.h x)) sm = (·, sm) <$> p.via fun x => vcall (.hash x) := by
  unfold runO
  rw [serve_via, ← serve_still]
  congr 1
end Sign
theorem signStep (hG : G.Fit) (i : Party G) (msg : Bytes) : MoveStep (.sign i msg) := by
  intro τ a sk σ h _
  have hm : σ.L.s.MaySign i msg ↔ σ.R.l.s.MaySign i msg := by unfold State.MaySign; rw [h.link.same.vouched]
  by_cases hc : σ.L.s.MaySign i msg
  · have := (both_run (a := a) hG.1 h.link (fun _ => id) _ (calls_viaH (G.Γ.sign (sk i) msg))).mono
      (Q' := Good τ) fun x y σ' r => .inr ⟨r.1, r.2.2.1.rel h r.2.1⟩
    unfold Both runL runR at this ⊢
    simp only [StateT.run, lHost, simHost, if_pos hc, if_pos (hm.1 hc)]
    simpa only [StateT.run, lRun_viaH, runO_viaH] using this
  · unfold Both runL runR
    simp only [StateT.run, lHost, simHost, if_neg hc, if_neg (fun e => hc (hm.2 e))]
    exact Cpl.pure (.inr ⟨rfl, h⟩)

/-! ## An honest deal -/
/-- A draw on both sides, followed by the rest. -/
theorem both_draw {α β γ : Type} {μ : PMF α} {f : α → LM G β} {g : α → SM G γ} {Q : β → γ → Joint G → Prop}
    (h : ∀ x, Both a σ (f x) (g x) Q) : Both a σ (StateT.lift (sample μ) >>= f) (draw μ >>= g) Q :=
  (Both.sample (Q := fun x y σ' => x = y ∧ σ' = σ) fun _ => ⟨rfl, rfl⟩).bind (by
    rintro x _ _ ⟨rfl, rfl⟩; exact h x)
theorem both_drawHolding {β γ : Type} {f : Holding G → LM G β} {g : Holding G → SM G γ} {Q : β → γ → Joint G → Prop}
    (h : ∀ x, Both a σ (f x) (g x) Q) : Both a σ (drawHolding >>= f) (drawHoldingV >>= g) Q :=
  Both.bind (Q := fun x y σ' => x = y ∧ σ = σ') (both_draw fun _ => Both.pure ⟨rfl, rfl⟩) (by
    rintro x _ _ ⟨rfl, rfl⟩; exact h x)
/-- A read on both sides, followed by the rest. -/
theorem both_read_bind (hG : G.Valid) {σ₀ : Joint G} (h : Link κ m σ) (r : Reads σ₀ σ) (hex : ∀ z, ¬ m.ex z) {z : Point G}
    (hz : isCoins z = false) {β γ : Type} {f : z.Ans → LM G β} {g : z.Ans → SM G γ} {Q : β → γ → Joint G → Prop}
    (k : ∀ x σ', Link κ m σ' → Reads σ₀ σ' → Both a σ' (f x) (g x) Q) : Both a σ (lRead z >>= f) (ask z >>= g) Q :=
  (both_read hG h hex z hz).bind (by
    rintro x _ σ' ⟨rfl, h', r', -⟩; exact k x σ' h' (r.trans r'))
/-- **What an honest dealer sends** is drawn alike on both sides. -/
theorem both_drawSent (hG : G.Valid) (h : Link κ m σ) (hex : ∀ z, ¬ m.ex z) :
    Both a σ (drawSent κ l) (drawSentV κ l) fun x y σ' => x = y ∧ Link κ m σ' ∧ Reads σ σ' := by
  unfold drawSent drawSentV
  refine both_draw fun cm => both_draw fun bodies => both_draw fun listed0 => ?_
  refine (Both.foldlM (fun _ x y σ' => x = y ∧ σ = σ') ?_ _ _ _ σ ⟨rfl, rfl⟩).bind ?_
  · rintro j _ x _ _ ⟨rfl, rfl⟩
    by_cases hj : j ∈ G.C
    · simp only [dif_pos hj]
      exact both_drawHolding fun _ => Both.pure ⟨rfl, rfl⟩
    · simp only [dif_neg hj]; exact Both.pure ⟨rfl, rfl⟩
  rintro held _ _ ⟨rfl, rfl⟩
  refine both_draw fun masks => both_draw fun hroots => ?_
  refine (Both.foldlM (fun _ x y σ'' => x = y ∧ Link κ m σ'' ∧ Reads σ σ'') ?_ _ _ _ σ ⟨rfl, h, Reads.refl _⟩).bind ?_
  · rintro j _ x _ σ'' ⟨rfl, k, r⟩
    by_cases hj : j ∈ G.C
    · simp only [dif_pos hj]
      exact both_read_bind hG k r hex rfl fun salt σ₁ k₁ r₁ => both_read_bind hG k₁ r₁ hex rfl fun rt σ₂ k₂ r₂ =>
        Both.pure ⟨rfl, k₂, r₂⟩
    · simp only [dif_neg hj]; exact Both.pure ⟨rfl, k, r⟩
  rintro roots _ σ'' ⟨rfl, k, r⟩
  exact both_read_bind hG k r hex rfl fun hd σ₁ k₁ r₁ => both_read_bind hG k₁ r₁ hex rfl fun w σ₂ k₂ r₂ =>
    both_draw fun u0 => Both.pure ⟨rfl, k₂, r₂⟩
/-- **An honest deal recorded on both sides.** -/
theorem Link.deal (h : Link κ m σ) (hd : ¬ σ.L.s.dealt κ l) (snt : Sent G) : Link κ m
    { σ with
      L := { σ.L with sent := update σ.L.sent κ (update (σ.L.sent κ) l (some snt)),
                      s := { σ.L.s with dealt := update σ.L.s.dealt κ (update (σ.L.s.dealt κ) l True) } },
      R := { σ.R with l := { σ.R.l with sent := update σ.R.l.sent κ (update (σ.R.l.sent κ) l (some snt)),
                                        s := { σ.R.l.s with dealt := update σ.R.l.s.dealt κ (update (σ.R.l.s.dealt κ) l True) } } } } := by
  have I := h.inv
  have up : ∀ {β : Type} (f : Fin G.U → Party G → β) (y : β) i, update f κ (update (f κ) l y) κ i =
      if i = l then y else f κ i := by
    intro β f y i
    by_cases h2 : i = l
    · subst h2; simp
    · simp [h2]
  refine ⟨⟨h.tabs.h, h.tabs.g, h.tabs.own, h.tabs.rest⟩,
    ⟨h.fresh.pre, h.fresh.lot, h.fresh.seed, h.fresh.master, h.fresh.rows⟩,
    ⟨by show update σ.L.sent κ _ = update σ.R.l.sent κ _; rw [h.draws.sent], h.draws.seeds, h.draws.masters, h.draws.lotOp,
      h.draws.lotEq, h.draws.rows, h.draws.pre⟩,
    ⟨by show update σ.L.s.dealt κ _ = update σ.R.l.s.dealt κ _; rw [h.same.dealt], h.same.sub, h.same.vouched, h.same.proc⟩,
    fun τ e => (h.others τ e).away (by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)), ⟨fun i e => ?_, fun l' i t hi e => ?_, I.dealOk, I.planOk, I.tableOk, I.v3Keys⟩,
    ⟨h.votes.v1, h.votes.v3, h.votes.tabs, h.votes.keys, h.votes.tabled⟩, h.kd, h.kf, h.nd, h.pd, h.tf, h.lf,
    fun e => ?_, fun e => ⟨(h.sf e).locks, (h.sf e).rows, (h.sf e).inbox, (h.sf e).decoded⟩⟩
  · show update σ.L.s.dealt κ (update (σ.L.s.dealt κ) l True) κ i
    change update σ.L.sent κ (update (σ.L.sent κ) l (some snt)) κ i ≠ none at e
    rw [up] at e ⊢
    by_cases c : i = l
    · rw [if_pos c]; trivial
    · rw [if_neg c] at e ⊢; exact I.sentDealt i e
  · obtain ⟨snt', e1, e2⟩ := I.gotH l' i t hi e
    refine ⟨snt', ?_, e2⟩
    show update σ.L.sent κ (update (σ.L.sent κ) l (some snt)) κ i = some snt'
    rw [up, if_neg, e1]
    rintro rfl
    exact hd (I.sentDealt _ (by simp [e1]))
  · obtain ⟨d, φ, ρ, w⟩ := h.sd e
    exact ⟨d, φ, ρ, w.held, w.locks, w.honest, w.corrupt, w.inbox, w.rows⟩
theorem dealStep (hG : G.Fit) : AskStep (G := G) .deal := by
  intro a κ l σ _ h _
  unfold lazyAct simAct
  refine Both.get_left (Both.getL_right ?_)
  by_cases hd : σ.L.s.dealt κ l
  · have hd' : σ.R.l.s.dealt κ l := h.link.same.dealt ▸ hd
    simp only [if_pos hd, if_pos hd']
    exact Both.pure (.inr ⟨rfl, h⟩)
  · have hd' : ¬ σ.R.l.s.dealt κ l := h.link.same.dealt ▸ hd
    simp only [if_neg hd, if_neg hd']
    refine (both_drawSent hG.1 h.link fun _ => id).bind ?_
    rintro snt _ σ' ⟨rfl, k, r⟩
    have h' := r.rel h k
    exact Both.modify_left (Both.modifyL_right (Both.pure (.inr ⟨rfl,
      h'.link.deal (by rw [r.s]; exact hd) snt, h'.flags.keyed, h'.flags.dealt⟩)))

/-! ## A corrupt dealer's submission, taken -/
/-- **A record of a corrupt dealer, made on both sides.** -/
theorem Link.give (hG : G.Valid) (h : Link κ m σ) {i : Party G} (hi : i ∈ G.C) (hg : (σ.L.s.proc κ l).got i = none)
    (t : (Dig × Scores G) × (Lot G → Dig) × Holding G × Bool) : Link κ m (σ.setS
      (σ.L.s.put κ l { σ.L.s.proc κ l with got := update (σ.L.s.proc κ l).got i (some t) })
      (σ.R.l.s.put κ l { σ.R.l.s.proc κ l with got := update (σ.R.l.s.proc κ l).got i (some t) }) σ.VS) := by
  have I := h.inv
  have S := h.same.proc κ l
  have old : ∀ j t', (σ.L.s.proc κ l).got j = some t' → update (σ.L.s.proc κ l).got i (some t) j = some t' := by
    intro j t' e
    rw [update_of_ne (by rintro rfl; simp [hg] at e)]; exact e
  let p : Process G := { σ.L.s.proc κ l with got := update (σ.L.s.proc κ l).got i (some t) }
  let p' : Process G := { σ.R.l.s.proc κ l with got := update (σ.R.l.s.proc κ l).got i (some t) }
  refine h.setS (s := σ.L.s.put κ l p) (s' := σ.R.l.s.put κ l p') hG
    (h.same.put (p := p) (p' := p') ⟨S.deal, S.plan, S.keys, S.table, S.v1, S.v3, fun j hj => ?_, fun j => ?_, S.inbox,
      S.rows⟩ κ l) (h.others_put l p p')
    (I.put (p := p) (fun _ e => e) (fun _ e => e) (fun j t' hj e => ?_) (fun d e => ?_) (I.planOk l) (I.tableOk l)
      (I.v3Keys l))
    (fun l' d e => (put_cases (·.deal) σ.L.s κ l p rfl κ l').trans e)
    (fun l' π e => (put_cases (·.plan) σ.L.s κ l p rfl κ l').trans e) rfl rfl
    (h.votes.setS _ (put_cases (·.keys) σ.L.s κ l p rfl κ) (put_cases (·.table) σ.L.s κ l p rfl κ)
      (put_cases (·.v1) σ.L.s κ l p rfl κ) (put_cases (·.v3) σ.L.s κ l p rfl κ))
    (fun e => ?_) fun e => (h.sf e).setS rfl (put_cases (·.inbox) σ.L.s κ l p rfl κ) (put_cases (·.rows) σ.L.s κ l p rfl κ)
  · show update (σ.L.s.proc κ l).got i (some t) j = update (σ.R.l.s.proc κ l).got i (some t) j
    by_cases e : j = i
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]; exact S.gotC j hj
  · show (update (σ.L.s.proc κ l).got i (some t) j).map _ = (update (σ.R.l.s.proc κ l).got i (some t) j).map _
    by_cases e : j = i
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]; exact S.gotH j
  · change update (σ.L.s.proc κ l).got i (some t) j = some t' at e
    rw [update_of_ne (by rintro rfl; exact hj hi)] at e
    exact I.gotH l j t' hj e
  · obtain ⟨ok, hc⟩ := I.dealOk l d e
    refine ⟨ok, fun j hj => ?_⟩
    obtain ⟨t', e1, e2⟩ := hc j hj
    exact ⟨t', old j t' e1, e2⟩
  · obtain ⟨d, φ, ρ, w⟩ := h.sd e
    have deal := put_cases (·.deal) σ.L.s κ l p rfl κ
    refine ⟨d, φ, ρ, (heldDeal_congr deal).trans w.held, w.locks, w.honest, fun b hb hC j hj v k => ?_,
      fun l' j u u' h1 h2 => w.inbox l' j u u' ?_ ?_, fun l' r r' h1 h2 => w.rows l' r r' ?_ ?_⟩
    · have hj' : j ∈ σ.L.s.echoers κ d := (echoers_congr deal : State.echoers _ κ d = _) ▸ hj
      rw [← w.corrupt b hb hC j hj' v k]
      show ((σ.L.s.put κ l p).proc κ j).pt b v k = _
      rw [put_proc]; split_ifs with c
      · obtain ⟨-, rfl⟩ := c
        obtain ⟨t', e1, -⟩ := (I.dealOk _ d (mem_echoers.1 hj').2).2 b (base_sub d hb)
        simp only [p, Process.pt, old b t' e1, e1]
      · rfl
    · exact (congrFun (put_cases (·.inbox) σ.L.s κ l p rfl κ l') j).symm.trans h1
    · exact (congrFun (put_cases (·.inbox) σ.R.l.s κ l p' rfl κ l') j).symm.trans h2
    · exact (put_cases (·.rows) σ.L.s κ l p rfl κ l').symm.trans h1
    · exact (put_cases (·.rows) σ.R.l.s κ l p' rfl κ l').symm.trans h2
theorem giveStep (hG : G.Fit) (i : Party G) : AskStep (.give i) := by
  intro a κ l σ _ h₀ _
  show Both a σ (lAct κ a l (.give i)) (runAct a κ l (.give i)) (Good κ)
  refine both_act ?_
  have h := h₀.sync hG.1
  generalize σ.sync κ = τ at h
  have hs := h.link.same.sub
  simp only [act, ← hs]
  rcases τ.L.s.sub κ i with _ | sub
  · exact Both.pure (.inr ⟨rfl, h⟩)
  by_cases hc : i ∈ G.C ∧ (τ.L.s.proc κ l).got i = none
  · have hc' : i ∈ G.C ∧ (τ.R.l.s.proc κ l).got i = none := ⟨hc.1, (h.link.same.proc κ l).got_none.1 hc.2⟩
    simp only [if_pos hc, if_pos hc', rootOf, LawfulMonad.bind_assoc, lRun_bind, runO_bind]
    rw [lRun_read (by rfl), runO_read]
    refine both_read_bind hG.1 h.link (Reads.refl τ) (fun _ => id) (by rfl) fun hd σ₁ k₁ r₁ => ?_
    rw [lRun_read (by rfl), runO_read]
    refine both_read_bind hG.1 k₁ r₁ (fun _ => id) (by rfl) fun w σ₂ k₂ r₂ => ?_
    rw [lRun_read (by rfl), runO_read]
    refine both_read_bind hG.1 k₂ r₂ (fun _ => id) (by rfl) fun salt σ₃ k₃ r₃ => ?_
    rw [lRun_read (by rfl), runO_read]
    refine both_read_bind hG.1 k₃ r₃ (fun _ => id) (by rfl) fun rt σ₄ k₄ r₄ => ?_
    have h₄ := r₄.rel h k₄
    refine Both.pure (.inr ⟨rfl, ?_⟩)
    rw [← r₄.s] at hc
    simp only [← r₄.s, ← r₄.sR]
    exact h₄.setS (h₄.link.give hG.1 hc.1 hc.2 _)
  · have hc' : ¬ (i ∈ G.C ∧ (τ.R.l.s.proc κ l).got i = none) :=
      fun e => hc ⟨e.1, (h.link.same.proc κ l).got_none.2 e.2⟩
    simp only [if_neg hc, if_neg hc']
    exact Both.pure (.inr ⟨rfl, h⟩)
end Freshet.Dealing.LazyViews
