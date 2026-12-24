import Freshet.Dealing.Proof.LazyViews.Steps
/-! # Requests that read no oracle: take, the echoes, vouch and the opening of keys

Both sides run the same tests on processes that agree. An echo of the deal adds an honest party whose points of the corrupt
base dealers' rows lie on the rows that the views game took, unless the lazy state shows false rows. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {σ : Joint G} {κ : Fin G.U} {l : Party G}

/-- **A new process of one party on both sides** that keeps its echo of the deal, corrupt dealers' points, column values,
decoded rows, keys, table and votes. -/
theorem Link.put_plain (hG : G.Valid) (h : Link κ m σ) {p p' : Process G} (hp : SameP p p')
    (inv : Inv κ { σ.L with s := σ.L.s.put κ l p }) (deal : p.deal = (σ.L.s.proc κ l).deal)
    (plan : ∀ π, (σ.L.s.proc κ l).plan = some π → p.plan = some π)
    (got : ∀ b, b ∈ G.C → p.got b = (σ.L.s.proc κ l).got b) (inbox : p.inbox = (σ.L.s.proc κ l).inbox)
    (inbox' : p'.inbox = (σ.R.l.s.proc κ l).inbox) (rows : p.rows = (σ.L.s.proc κ l).rows)
    (rows' : p'.rows = (σ.R.l.s.proc κ l).rows) (keys : p.keys = (σ.L.s.proc κ l).keys)
    (table : p.table = (σ.L.s.proc κ l).table) (v1 : p.v1 = (σ.L.s.proc κ l).v1) (v3 : p.v3 = (σ.L.s.proc κ l).v3) :
    Link κ m (σ.setS (σ.L.s.put κ l p) (σ.R.l.s.put κ l p') σ.VS) :=
  h.setS_plain hG (h.same.put hp κ l) (h.others_put l p p') inv (put_cases (·.deal) _ κ l p deal κ)
    (fun l' π e => by
      rw [put_proc]; split_ifs with c
      · obtain ⟨-, rfl⟩ := c; exact plan π e
      · exact e)
    (fun l' b hb => put_cases (·.got b) _ κ l p (got b hb) κ l')
    (fun l' => ⟨put_cases (·.inbox) _ κ l p inbox κ l', put_cases (·.inbox) _ κ l p' inbox' κ l'⟩)
    (fun l' => ⟨put_cases (·.rows) _ κ l p rows κ l', put_cases (·.rows) _ κ l p' rows' κ l'⟩)
    (h.votes.setS _ (put_cases (·.keys) _ κ l p keys κ) (put_cases (·.table) _ κ l p table κ)
      (put_cases (·.v1) _ κ l p v1 κ) (put_cases (·.v3) _ κ l p v3 κ))

/-- `both_act_pure`, with the updated joint state as a variable. -/
theorem act_pure_at (hG : G.Valid) {x : Ask G} (h : Rel κ σ)
    (k : ∀ τ : Joint G, Rel κ τ → Synced κ τ.L → Synced κ τ.R.l → ∃ r r', act τ.L.s κ l a x = pure r ∧
      act τ.R.l.s κ l a x = pure r' ∧ Good κ r.1 r'.1 (τ.setS r.2 r'.2 τ.VS)) :
    Both a σ (lAct κ a l x) (runAct a κ l x) (Good κ) := both_act_pure hG h (k _)

/-! ## Take -/
theorem takeStep (hG : G.Fit) (i : Party G) : AskStep (.take i) := by
  intro a κ l σ _ h _
  have hV := hG.1
  show Both a σ (get >>= _) (getL >>= _) _
  refine Both.get_left (Both.getL_right ?_)
  by_cases hi : i ∈ G.C
  · simp only [if_pos hi]
    refine act_pure_at hV h fun τ r _ _ => ⟨(none, τ.L.s), (none, τ.R.l.s), ?_, ?_, .inr ⟨rfl, r⟩⟩
    · simp only [act]; rw [if_neg fun c => c.1 hi]
    · simp only [act]; rw [if_neg fun c => c.1 hi]
  · simp only [if_neg hi]
    have sp := h.link.same.proc κ l
    rw [← h.link.draws.sent, ← h.link.same.dealt]
    rcases hs : σ.L.sent κ i with _ | snt
    · exact Both.pure (.inr ⟨rfl, h⟩)
    · dsimp only
      by_cases c : σ.L.s.dealt κ i ∧ (σ.L.s.proc κ l).got i = none
      · rw [if_pos c, if_pos ⟨c.1, sp.got_none.1 c.2⟩]
        refine Both.modify_left (Both.modifyL_right (Both.pure (.inr ⟨rfl, h.setS ?_⟩)))
        have I := h.link.inv
        refine h.link.put_plain hV ⟨sp.deal, sp.plan, sp.keys, sp.table, sp.v1, sp.v3, fun j hj => ?_, fun j => ?_,
          sp.inbox, sp.rows⟩ (I.put (fun _ e => e) (fun _ e => e) (fun j t hj e => ?_) (fun d e => ?_)
            (I.planOk l) (I.tableOk l) (I.v3Keys l)) rfl (fun _ e => e) (fun b hb => ?_) rfl rfl rfl rfl rfl rfl rfl rfl
        · have : j ≠ i := fun e => hi (e ▸ hj)
          simp only [update_of_ne this]; exact sp.gotC j hj
        · by_cases e : j = i
          · subst e; simp
          · simp only [update_of_ne e]; exact sp.gotH j
        · by_cases e' : j = i
          · subst e'
            simp only [update_self, Option.some.injEq] at e
            exact ⟨snt, hs, e ▸ rfl⟩
          · simp only [update_of_ne e'] at e; exact I.gotH l j t hj e
        · refine ⟨(I.dealOk l d e).1, fun j hj => ?_⟩
          obtain ⟨t, h1, h2⟩ := (I.dealOk l d e).2 j hj
          have : j ≠ i := fun e' => by rw [e', c.2] at h1; cases h1
          exact ⟨t, by simp only [update_of_ne this]; exact h1, h2⟩
        · have : b ≠ i := fun e => hi (e ▸ hb)
          simp only [update_of_ne this]
      · rw [if_neg c, if_neg fun c' => c ⟨c'.1, sp.got_none.2 c'.2⟩]
        exact Both.pure (.inr ⟨rfl, h⟩)

/-! ## Echoes -/
theorem SameP.echoes {p p' : Process G} (h : SameP p p') {d : Deal G}
    (e : ∀ i ∈ d.counted, ∃ x, p.got i = some (d.hd i, d.cm i, x, true)) :
    ∀ i ∈ d.counted, ∃ x, p'.got i = some (d.hd i, d.cm i, x, true) := fun i hi => by
  obtain ⟨x, hx⟩ := e i hi
  obtain ⟨⟨t1, t2, t3, t4⟩, h1, h2, h3, h4⟩ := h.got hx
  dsimp only at h2 h3 h4
  exact ⟨t3, by rw [h1, h2, h3, h4]⟩
/-- New echoes keep a session's locks, unless they show false rows. -/
theorem SessWith.echo (hG : G.Valid) {d : Deal G} {φ : Free G} {ρ : Party G → Fin G.V → Fin 4 → Row G}
    (w : SessWith σ κ d φ ρ) {s s' : State G} (inv : Inv κ { σ.L with s := s }) (hb : ¬ RowsBad s)
    (deal : ∀ l d, (σ.L.s.proc κ l).deal = some d → (s.proc κ l).deal = some d)
    (got : ∀ l, (s.proc κ l).got = (σ.L.s.proc κ l).got)
    (inbox : ∀ l, (s.proc κ l).inbox = (σ.L.s.proc κ l).inbox ∧ (s'.proc κ l).inbox = (σ.R.l.s.proc κ l).inbox)
    (rows : ∀ l, (s.proc κ l).rows = (σ.L.s.proc κ l).rows ∧ (s'.proc κ l).rows = (σ.R.l.s.proc κ l).rows) :
    SessWith (σ.setS s s' σ.VS) κ d φ ρ where
  held := heldDeal_mono hG deal w.held
  locks := w.locks
  honest := w.honest
  corrupt b hb' hC j hj v k := by
    obtain ⟨l0, -, hl0⟩ := (heldDeal_iff hG).1 w.held
    have fit : ∃ p : Row G, ∀ j ∈ s.echoers κ d, (s.proc κ j).pt b v k = Locks.evalRow p (G.x j) := by
      by_contra hn
      refine hb ⟨κ, l0, d, holdsDeal_mono deal hl0, b, hb', hC, v, k, s.echoers κ d, fun j hj => ?_, hn⟩
      obtain ⟨h1, h2⟩ := mem_echoers.1 hj
      obtain ⟨t, ht, -⟩ := (inv.dealOk j d h2).2 b (base_sub d hb')
      exact ⟨h1, h2, fun e => by rw [show (s.proc κ j).got b = some t from ht] at e; cases e⟩
    obtain ⟨p, hp⟩ := fit
    have same := evalRow_eq_of_agree hG (σ.L.s.echoers κ d) (echoers_card hG hl0) p (ρ b v k) fun j hj => by
      obtain ⟨h1, h2⟩ := mem_echoers.1 hj
      rw [← hp j (mem_echoers.2 ⟨h1, deal j d h2⟩), ← w.corrupt b hb' hC j hj v k]
      unfold Process.pt; rw [got]
    rw [← same]; exact hp j hj
  inbox l j u u' h1 h2 := w.inbox l j u u' (by rw [← (inbox l).1]; exact h1) (by rw [← (inbox l).2]; exact h2)
  rows l r r' h1 h2 := w.rows l r r' (by rw [← (rows l).1]; exact h1) (by rw [← (rows l).2]; exact h2)

theorem echoDealStep (hG : G.Fit) (d : Deal G) : AskStep (.echoDeal d) := by
  intro a κ l σ _ h _
  have hV := hG.1
  refine act_pure_at hV h fun τ r _ _ => ⟨_, _, rfl, rfl, ?_⟩
  have sp := r.link.same.proc κ l
  have I := r.link.inv
  by_cases c : (τ.L.s.proc κ l).deal = none ∧ d.Ok ∧
      ∀ i ∈ d.counted, ∃ x, (τ.L.s.proc κ l).got i = some (d.hd i, d.cm i, x, true)
  · rw [if_pos c, if_pos ⟨sp.deal ▸ c.1, c.2.1, sp.echoes c.2.2⟩]
    set p : Process G := { τ.L.s.proc κ l with deal := some d } with hp
    set p' : Process G := { τ.R.l.s.proc κ l with deal := some d } with hp'
    by_cases hb : RowsBad (τ.L.s.put κ l p)
    · exact .inl (.inl hb)
    refine .inr ⟨rfl, r.setS ?_⟩
    have inv : Inv κ { τ.L with s := τ.L.s.put κ l p } :=
      I.put (fun _ e => by rw [c.1] at e; cases e) (fun _ e => e) (I.gotH l)
        (fun d' e => by
          obtain rfl : d = d' := Option.some.inj e
          refine ⟨c.2.1, fun i hi => ?_⟩
          obtain ⟨x, hx⟩ := c.2.2 i hi
          exact ⟨_, hx, rfl⟩) (I.planOk l) (I.tableOk l) (I.v3Keys l)
    have deal : ∀ l' d', (τ.L.s.proc κ l').deal = some d' → ((τ.L.s.put κ l p).proc κ l').deal = some d' :=
      fun l' d' e => by
        rw [put_proc]; split_ifs with c'
        · obtain ⟨-, rfl⟩ := c'; rw [c.1] at e; cases e
        · exact e
    refine r.link.setS hV (r.link.same.put (p := p) (p' := p')
      ⟨rfl, sp.plan, sp.keys, sp.table, sp.v1, sp.v3, sp.gotC, sp.gotH, sp.inbox, sp.rows⟩ κ l) (r.link.others_put l p p')
      inv deal (fun l' π e => (put_cases (·.plan) _ κ l p rfl κ l').trans e) rfl rfl
      (r.link.votes.setS _ (put_cases (·.keys) _ κ l p rfl κ) (put_cases (·.table) _ κ l p rfl κ)
        (put_cases (·.v1) _ κ l p rfl κ) (put_cases (·.v3) _ κ l p rfl κ)) (fun e => ?_) fun e => ?_
    · obtain ⟨d0, φ, ρ, w⟩ := r.link.sd e
      exact ⟨d0, φ, ρ, w.echo hV inv hb deal (put_cases (·.got) _ κ l p rfl κ)
        (fun l' => ⟨put_cases (·.inbox) _ κ l p rfl κ l', put_cases (·.inbox) _ κ l p' rfl κ l'⟩)
        fun l' => ⟨put_cases (·.rows) _ κ l p rfl κ l', put_cases (·.rows) _ κ l p' rfl κ l'⟩⟩
    · exact (r.link.sf e).setS rfl (put_cases (·.inbox) _ κ l p rfl κ) (put_cases (·.rows) _ κ l p rfl κ)
  · rw [if_neg c, if_neg fun c' => c ⟨sp.deal ▸ c'.1, c'.2.1, sp.symm.echoes c'.2.2⟩]
    exact .inr ⟨rfl, r⟩

theorem echoPlanStep (hG : G.Fit) (π : Plan G) : AskStep (.echoPlan π) := by
  intro a κ l σ _ h _
  have hV := hG.1
  refine act_pure_at hV h fun τ r _ _ => ⟨_, _, rfl, rfl, ?_⟩
  have sp := r.link.same.proc κ l
  have I := r.link.inv
  by_cases c : (τ.L.s.proc κ l).plan = none ∧ τ.L.s.HoldsDeal κ l π.deal ∧ π.Ok
  · rw [if_pos c, if_pos ⟨sp.plan ▸ c.1, r.link.same.holdsDeal.1 c.2.1, c.2.2⟩]
    refine .inr ⟨rfl, r.setS ?_⟩
    have new : ∀ π', (τ.L.s.proc κ l).plan = some π' → some π = some π' := fun _ e => by rw [c.1] at e; cases e
    exact r.link.put_plain hV ⟨sp.deal, rfl, sp.keys, sp.table, sp.v1, sp.v3, sp.gotC, sp.gotH, sp.inbox, sp.rows⟩
      (I.put (fun _ e => e) new (I.gotH l) (I.dealOk l)
        (fun π' e => by obtain rfl : π = π' := Option.some.inj e; exact c.2) (I.tableOk l) (I.v3Keys l))
      rfl new (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [if_neg c, if_neg fun c' => c ⟨sp.plan ▸ c'.1, r.link.same.holdsDeal.2 c'.2.1, c'.2.2⟩]
    exact .inr ⟨rfl, r⟩

/-! ## Vouch -/
theorem vouchStep (hG : G.Fit) (k : Fin G.K) : AskStep (.vouch k) := by
  intro a κ l σ _ h _
  have hV := hG.1
  refine act_pure_at hV h fun τ r _ _ => ?_
  have sp := r.link.same.proc κ l
  have I := r.link.inv
  simp only [act]
  rw [← sp.keys, ← sp.table]
  rcases (τ.L.s.proc κ l).keys k with _ | t
  · exact ⟨_, _, rfl, rfl, .inr ⟨rfl, r⟩⟩
  rcases (τ.L.s.proc κ l).table with _ | ⟨tab, ent⟩
  · exact ⟨_, _, rfl, rfl, .inr ⟨rfl, r⟩⟩
  refine ⟨_, _, rfl, rfl, .inr ⟨rfl, r.setS ?_⟩⟩
  exact r.link.setS_plain hV
    ⟨r.link.same.dealt, r.link.same.sub, congrArg (List.cons _) r.link.same.vouched, r.link.same.proc⟩ (fun _ e => by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip))
    ⟨I.sentDealt, I.gotH, I.dealOk, I.planOk, I.tableOk, I.v3Keys⟩ (fun _ => rfl) (fun _ _ e => e) (fun _ _ _ => rfl)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    (r.link.votes.setS _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)

/-! ## The opening of keys -/
/-- The shares of openings that an honest dealer's record gives are equal on both sides. -/
theorem holdingAt_op (h : Draws σ) (i l : Party G) : (holdingAt κ σ.L i l).op = (holdingAt κ σ.R.l i l).op := by
  unfold holdingAt
  rw [← h.sent]
  rcases σ.L.sent κ i with _ | snt
  · rfl
  · funext b
    have e := h.lotOp κ i b
    have e' : ∀ o : Option (G.Bits × Op), (o.map fun y => throughC y.2 (fun c => (snt.held c).op b) l) =
        (o.map Prod.snd).map fun y => throughC y (fun c => (snt.held c).op b) l := fun o => by cases o <;> rfl
    dsimp only
    rw [e', e', e]

theorem openKeysStep (hG : G.Fit) (hs : SessionStep G) (hk : KeysStep G) : AskStep (G := G) .openKeys := by
  intro a κ l σ _ h hb
  have hV := hG.1
  refine ready_keys hs hk h hb fun σ h _ _ => act_pure_at hV h fun τ r s1 s2 => ?_
  have sp := r.link.same.proc κ l
  simp only [act]
  rw [← sp.plan]
  rcases (τ.L.s.proc κ l).plan with _ | π
  · exact ⟨_, _, rfl, rfl, .inr ⟨rfl, r⟩⟩
  dsimp only
  by_cases c : τ.L.s.HoldsPlan κ l π
  · rw [if_pos c, if_pos (r.link.same.holdsPlan.1 c)]
    refine ⟨_, _, rfl, rfl, .inr ⟨?_, r⟩⟩
    refine congrArg some (funext fun k => funext fun i => ?_)
    split_ifs with hC
    · rfl
    · rcases ht : (τ.L.s.proc κ l).got (π.place (.inl k) i).1 with _ | t
      · rw [sp.got_none.1 ht]
      · obtain ⟨t', ht', -⟩ := sp.got ht
        rw [ht']
        simp only [Option.map_some, Option.getD_some]
        rw [s1 l _ t hC ht, s2 l _ t' hC ht', holdingAt_op r.link.draws]
  · rw [if_neg c, if_neg fun c' => c (r.link.same.holdsPlan.2 c')]
    exact ⟨_, _, rfl, rfl, .inr ⟨rfl, r⟩⟩
end Freshet.Dealing.LazyViews
