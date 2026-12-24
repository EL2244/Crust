import Model.SR.TwJ
namespace E2E.SR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {m m' : Inner} {hs hs' : List Nat}
  {ρ ρ' : Rec K} {cur : Option (RProc K)} {u u' : Msg}

theorem Static.grow (h : Static c s x P) (e : Ext s s') (g : Grow x y) : Static c s' y P := twStatic_grow h e g
theorem Sealed.grow (h : Sealed c.U x P) (hp : ∀ j ∈ others c.U P, P.pk j < x.1.names.length) (g : Grow x y) : Sealed c.U y P :=
  twSealed_grow h hp g
theorem Core.grow (h : Core c s x P u ρ) (e : Ext s s') (g : Grow x y) : Core c s' y P u ρ := twCore_grow h e g
theorem Core.static (h : Core c s x P u ρ) : Static c s x P := h.pr.static
theorem Core.pk_lt (h : Core c s x P u ρ) : ∀ j ∈ others c.U P, P.pk j < x.1.names.length := h.pr.pk_lt
theorem Core.seeds_lt (h : Core c s x P u ρ) : ∀ a ∈ P.seeds, a < x.1.names.length := h.pr.seeds_lt
theorem Sent.grow (h : Sent c s x P m hs ρ) (e : Ext s s') (g : Grow x y) : Sent c s' y P m hs ρ :=
  let ⟨u, a, b⟩ := h.core
  ⟨⟨u, a.grow e g, b⟩, h.round, h.tags.grow (fun v hv => a.pk_lt _ (peers_others (a.pr.tl v hv))) g, e.log _ h.log⟩
theorem Core.setSk (h : Core c s x P u ρ) (k : Nat) : Core c s x { P with sk := k } u { ρ with P := { ρ.P with sk := k } } :=
  twCore_setSk h k
theorem Sent.setSk (h : Sent c s x P m hs ρ) (k : Nat) : Sent c s x { P with sk := k } m hs { ρ with P := { ρ.P with sk := k } } :=
  let ⟨u, a, b⟩ := h.core; ⟨⟨u, a.setSk k, b⟩, h.round, h.tags, h.log⟩
theorem Base.grow (B : Base c s x) (g : Grow x y) (so : Sound y) (e : s'.disk = s.disk) : Base c s' y := twBase_grow B g so e
theorem Base.says (B : Base c s x) (h : Core c s x P u ρ) : Says c s x P u ρ := twSays B h
theorem Inv0.base (I : Inv0 c cur s x σ z) : Base c s x := twBase I
theorem Inv0.says (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) : Says c s x P u ρ := I.base.says h

theorem Core.shape (h : Core c s x P u ρ) :
    (P.round = 2 ∧ ρ.x = none ∧ P.cs = none ∧ P.t.tr P.i = [] ∧ ρ.tl = [] ∧ ρ.seed = none ∧ P.key = none) ∨
    (3 ≤ P.round ∧ P.round ≤ lastRound (c.U.par P.hd) ∧ ρ.x ≠ none ∧ P.key = none ∧
      (P.cs ≠ none → P.hd.kind ≠ .reshare ∧ (c.U.par P.hd).stop P.i ≤ (csOf P).length) ∧
      (P.cs = none → (P.t.tr P.i).length < (c.U.par P.hd).stop P.i ∨ ¬ (c.U.par P.hd).keeps P.i)) ∨
    (P.round = lastRound (c.U.par P.hd) + 1 ∧ ρ.x = none ∧ P.hd.kind ≠ .batch ∧ (c.U.par P.hd).keeps P.i ∧ ¬ Old P ∧ u = {} ∧ P.cs ≠ none ∧
      ρ.tl = toG c.U P .stored ∧ ρ.seed = none ∧ P.key ≠ none) := h.pr.shape
theorem Core.before (h : Core c s x P u ρ) (hr : 3 ≤ P.round) : ∃ P0 u0 ρ0 r sum rc, Core c s x P0 u0 ρ0 ∧ Got c x P0 r sum rc P.th ∧
    ρ0.rid = ρ.rid ∧ P0.i = P.i ∧ P0.hd = P.hd ∧ P0.name = P.name ∧ P0.p = P.p ∧ P0.sv = P.sv ∧ P0.pk = P.pk ∧ P0.rk = P.rk ∧
    P0.seeds = P.seeds ∧ P0.round + 1 = P.round :=
  let ⟨a, b, d, e, f, g, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, _⟩ := twBefore h hr
  ⟨a, b, d, e, f, g, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3⟩
theorem Core.same_th (so : Sound x) (h : Core c s x P u ρ) (h' : Core c s x Q u' ρ') (et : P.th = Q.th) :
    ρ.rid = ρ'.rid ∧ P.hd = Q.hd ∧ P.name = Q.name ∧ P.round = Q.round ∧ ((ρ.x = none ↔ ρ'.x = none) → csOf P = csOf Q) :=
  let ⟨a, b, d, e, f⟩ := twSame so h h' et; ⟨a, b, d, e, fun _ => f⟩
theorem Core.same_cs (so : Sound x) (h : Core c s x P u ρ) (h' : Core c s x Q u' ρ') (et : P.th = Q.th) : csOf P = csOf Q :=
  (twSame so h h' et).2.2.2.2
theorem Core.same_rid (so : Sound x) (h : Core c s x P u ρ) (h' : Core c s x Q u' ρ') (e : ρ.rid = ρ'.rid) :
    P.hd = Q.hd ∧ P.name = Q.name ∧ (P.i = Q.i → P.nonce = Q.nonce ∧ P.p = Q.p) := twRid so h h' e
theorem Core.same_sort (so : Sound x) (h : Core c s x P u ρ) (h' : Core c s x Q u' ρ') (e : ρ.rid = ρ'.rid) (r : P.round = Q.round) :
    ρ.x = none ↔ ρ'.x = none := h.pr.shape.sort h'.pr.shape (twRid so h h' e).1 r
theorem Base.twinC (B : Base c s x) (h : Core c s x P u ρ) (h' : Core c s x Q u' ρ') (ei : P.i = Q.i) (et : P.th = Q.th) :
    Twin c.U x.1 P Q ∧ u = u' ∧ ρ.rid = ρ'.rid ∧ ρ.x = ρ'.x ∧ ρ.tl = ρ'.tl ∧ planB x.1 ρ = planB x.1 ρ' ∧
      (hsOf c P u).map x.1.name = (hsOf c Q u').map x.1.name ∧
      (Sealed c.U x P → Sealed c.U x Q → x.1.name P.sk = x.1.name Q.sk) := twTwinC' B.sound h (fun _ => B.one) h' ei et
theorem Base.twin (B : Base c s x) (h : Sent c s x P m hs ρ) (h' : Sent c s x Q m' hs' ρ') (ei : P.i = Q.i) (et : P.th = Q.th) :
    Twin c.U x.1 P Q ∧ m = m' ∧ ρ.rid = ρ'.rid ∧ ρ.x = ρ'.x ∧ ρ.tl = ρ'.tl ∧ planB x.1 ρ = planB x.1 ρ' ∧
      hs.map x.1.name = hs'.map x.1.name ∧ (Sealed c.U x P → Sealed c.U x Q → x.1.name P.sk = x.1.name Q.sk) := twTwin B h h' ei et
theorem Base.one_rec (B : Base c s x) (h : Sent c s x P m hs ρ) (h' : Sent c s x Q m' hs' ρ) : P = Q ∧ m = m' ∧ hs = hs' := twOne B h h'
theorem Base.one_place (B : Base c s x) (h : Core c s x P u ρ) (h' : Core c s x Q u' ρ') (e : ρ.rid = ρ'.rid) (ei : P.i = Q.i) :
    P.share = Q.share ∧ P.old = Q.old ∧ x.1.name P.sv = x.1.name Q.sv ∧
      (∀ j ∈ others c.U P, j ∉ keyPlaces (c.U.par P.hd) P.i → x.1.name (P.pk j) = x.1.name (Q.pk j)) ∧
      (P.hd.kind = .batch → Kin c.U x.1 P Q) := twOnePlace B h h' e ei
theorem Base.old_pair (B : Base c s x) (h : Static c s x P) (h' : Static c s x Q) (e : P.hd = Q.hd) (en : P.name = Q.name)
    (hj : Q.i ∈ others c.U P) (hk : Q.i ∉ keyPlaces (c.U.par P.hd) P.i) (_hc : (c.U.par P.hd).C Q.i = false) :
    x.1.name (P.pk Q.i) = x.1.name (Q.pk P.i) := twOldPair B h h' e en hj hk
theorem Kin.planS (k : Kin c.U x.1 P Q) (e : Q.hd = P.hd) (ei : Q.i = P.i) (er : Q.rid = P.rid) (rk : P.rk.map (·.1) = partners (c.U.par P.hd) P.i)
    (alts rid) : planS c.U alts x.1 Q rid = planS c.U alts x.1 P rid := twPlanS k e ei er rk alts rid
theorem SealedAt.same {th w G k k'} (h : SealedAt x P th w G k) (h' : SealedAt x Q th w G k') (ei : Q.i = P.i)
    (e : ∀ j ∈ G, x.1.name (P.pk j) = x.1.name (Q.pk j)) : x.1.name k = x.1.name k' := twSealedSame h h' ei e

theorem Inv.all_open (I : Inv c none s x σ z) (h : Open c s x σ P m ρ) (hr : 4 ≤ P.round ∨ P.hd.kind = .batch) {j : Id}
    (hj : j ∈ peers c.U P.hd P.i P.round) (hc : (c.U.par P.hd).C j = false) :
    ∃ Q m' ρ', Open c s x σ Q m' ρ' ∧ Q.i = j ∧ Q.th = P.th ∧ x.1.name (Q.pk P.i) = x.1.name (P.pk j) := by
  obtain ⟨_, a, b, _⟩ := h.sent
  obtain ⟨_, co⟩ := a.core'
  obtain ⟨_, _, e, _⟩ := b.isVk
  exact I.toInv0.all_openC co b (by rw [e]; exact (I.msgs ..).1 (by rw [← e, h.2]; rfl)) hr (fun _ e => nomatch e)
    (fun _ _ _ => (I.msgs ..).2) hj hc
theorem Inv0.prev' (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (hr : 4 ≤ P.round)
    (hm : ∀ P0 u0 ρ0, Core c s x P0 u0 ρ0 → Sealed c.U x P0 → (look x.1.opened (x.1.name P0.sk)).isSome → ρ0.x ≠ none → ρ0.rid = ρ.rid →
      P0.i = P.i → P0.round + 1 = P.round → (look σ.msgs (x.1.name P0.sk)).isSome) :
    ∃ Q m' ρ' r sum rc, Open c s x σ Q m' ρ' ∧ ρ'.x ≠ none ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i ∧ Q.round + 1 = P.round ∧
      Got c x Q r sum rc P.th ∧ Kin c.U x.1 Q P ∧ Q.seeds.map x.1.name = P.seeds.map x.1.name := by
  obtain ⟨P0, _, ρ0, r, sum, rc, c0, g, sl, op, _, nx, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.under hr
  obtain ⟨Q, m', hs', ρ', rg, en, ei, et⟩ := I.reg_of c0 sl
  obtain ⟨_, cq⟩ := rg.sent.core'
  obtain ⟨t, _, e1, e2, _⟩ := I.base.twinC cq c0 ei et
  refine ⟨Q, m', ρ', r, sum, rc, rg.open I (en ▸ hm _ _ _ c0 sl op nx a1 a2 a8), e2 ▸ nx, e1.trans a1, ei.trans a2,
    by rw [← t.more.1, a8], ⟨?_, ?_, .inr ⟨rg.sealed, en ▸ op⟩, et ▸ g.hth⟩, ⟨a5 ▸ t.pk, a4 ▸ t.sv, a6 ▸ t.rk⟩, a7 ▸ t.seeds⟩
  · rw [← t.eqs.1, ei, ← t.more.1]; exact g.rcpt
  · rw [← t.eqs.1, ← t.more.1]; exact g.len
theorem Inv0.prev (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (hr : 4 ≤ P.round)
    (hm : ∀ th i ids l, th ≠ P.th → (look x.1.opened (.vk th i false ids l)).isSome → (look σ.msgs (.vk th i false ids l)).isSome) :
    ∃ Q m' ρ' r sum rc, Open c s x σ Q m' ρ' ∧ ρ'.x ≠ none ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i ∧ Q.round + 1 = P.round ∧
      Got c x Q r sum rc P.th ∧ Kin c.U x.1 Q P := by
  obtain ⟨Q, m', ρ', r, sum, rc, a1, a2, a3, a4, a5, a6, a7, _⟩ := I.prev' h hr fun P0 _ _ c0 sl op _ _ _ rd => by
    obtain ⟨_, _, e, _⟩ := sl.isVk
    rw [e] at op ⊢
    exact hm _ _ _ _ (fun q => by have := (twSame I.sound c0 h q).2.2.2.1; omega) op
  exact ⟨Q, m', ρ', r, sum, rc, a1, a2, a3, a4, a5, a6, a7⟩
theorem Inv0.open_same (I : Inv0 c cur s x σ z) (h : Open c s x σ P m ρ) (h' : Open c s x σ Q m' ρ') (hx : ρ.x ≠ none)
    (e : ρ.rid = ρ'.rid) (er : P.round = Q.round) : P.th = Q.th ∧ (P.i = Q.i → P = Q ∧ m = m' ∧ ρ = ρ') := by
  obtain ⟨_, a, a', _⟩ := h.sent; obtain ⟨_, b, b', _⟩ := h'.sent
  obtain ⟨_, ca⟩ := a.core'; obtain ⟨_, cb⟩ := b.core'
  have hx' : ρ'.x ≠ none := fun q => hx ((ca.same_sort I.sound cb e er).2 q)
  have et := Option.some.inj (((I.line ρ.rid P.round P.th).2 ⟨_, _, _, h, hx, rfl, rfl, rfl⟩).symm.trans
    ((I.line ρ.rid P.round Q.th).2 ⟨_, _, _, h', hx', e.symm, er.symm, rfl⟩))
  refine ⟨et, fun ei => ?_⟩
  have n := (I.base.twin a b ei et).2.2.2.2.2.2.2 a' b'
  obtain ⟨_, r⟩ := h.1; obtain ⟨_, r'⟩ := h'.1
  cases Option.some.inj (r.entry.symm.trans (n ▸ r'.entry))
  have := I.base.one_rec a b
  exact ⟨this.1, this.2.1, rfl⟩
theorem Core.not_phase (so : Sound x) (h : Core c s x P u ρ) {t I b pcs} (pc : PChain x t I b pcs P.th) : False := by
  by_cases e : csOf P = []
  · obtain ⟨_, _, _, _, _, f, _, q⟩ := h.pr.hrid
    rw [← q e] at f
    rcases pc.inv with ⟨_, g⟩ | ⟨_, _, _, _, _, g⟩ <;> cases f.inj so g
  · have := h.pr.chain e
    split at this <;> exact this.not_p so pc
theorem PSent.chain {κ th th'} {m : Inner} (h : PSent c s x σ P κ th th' m) : PChain x κ.2.1 κ.2.2.1 κ.2.2.2 [.nil] th' :=
  .view (cs := []) (.sign h.sign) rfl h.view
theorem Chain.last {rid hd cs th} (h : Chain x c.U rid hd cs th) : ∃ t a, Hs x (.view t a) th := by
  cases h with
  | first _ _ _ _ a => exact ⟨_, _, a⟩
  | view _ _ a => exact ⟨_, _, a⟩
/-- No tag between two places on the th of a round stands aside. -/
theorem Core.not_aside (so : Sound x) (h : Core c s x P u ρ) {k nm i j v} (ne : i ≠ j) (a : Aside c s x σ k nm i j P.th v) : False := by
  cases nm <;> first | exact a | skip
  · obtain ⟨_, _, _, _, b, _⟩ := a; exact h.not_phase so b.chain
  · obtain ⟨_, _, _, _, b, _⟩ := a; exact h.not_phase so b
  · rcases a with ⟨_, _, _, _, _, b, _⟩ | ⟨_, _, _, _, _, b, _⟩
    · by_cases e : csOf P = []
      · obtain ⟨_, _, _, _, _, f, _, q⟩ := h.pr.hrid
        rw [← q e] at f; cases f.inj so b
      · have := h.pr.chain e
        split at this
        · obtain ⟨_, _, _, _, g⟩ := this; obtain ⟨_, _, f⟩ := g.last; cases f.inj so b
        · obtain ⟨_, _, f⟩ := this.last; cases f.inj so b
    · unfold ticketCall at b; injection b with _ _ b; exact ne b.symm
theorem Inv.shown_run (I : Inv c none s x σ z) (h : Core c s x P u ρ) (sl : Sealed c.U x P)
    (ho : (look x.1.opened (x.1.name P.sk)).isSome) {nm : Tn} {j : Id} {v : Vec} (hj : j ∈ others c.U P)
    (hp : (look x.1.priv (x.1.name (P.pk j), .echo nm j P.i P.th v)).isSome) : (x.1.name (P.pk j), .echo nm j P.i P.th v) ∈ σ.shown ∧
      (4 ≤ P.round ∨ P.hd.kind = .batch →
        ∃ Q m' ρ', Open c s x σ Q m' ρ' ∧ Q.i = j ∧ Q.th = P.th ∧ (nm, P.i) ∈ ρ'.tl ∧ v = tval (P.at c.U).f nm m'.1.ent P.i) := by
  have so := I.sound; have I0 := I.toInv0
  obtain ⟨z0, hz⟩ := Option.isSome_iff_exists.1 hp
  rcases I.echo _ _ _ _ _ _ _ hz with ⟨Q, m', hs', ρ', k, rfl, et, tl, ev, en, e3⟩ | as
  · have r := k.reg (P := P) (fun _ e => nomatch e) et
    obtain ⟨_, cq⟩ := r.sent.core'
    have sm := twSame so cq h et
    have ef : (Q.at c.U).f = (P.at c.U).f := by unfold RProc.at; rw [sm.2.1]
    have op : 4 ≤ P.round ∨ P.hd.kind = .batch → Open c s x σ Q m' ρ' := fun hr => by
      have pj : Q.i ∈ peers c.U P.hd P.i P.round := by
        have a := cq.pr.tl _ tl; rw [sm.2.1, sm.2.2.2.1] at a
        have b : Q.i ∈ peers c.U P.hd P.i P.round ∨ (P.hd.kind = .reshare ∧ P.round = 7) := by
          by_cases w : P.hd.kind = .reshare ∧ P.round = 7
          · exact .inr w
          · exact .inl ((peers_listed w).2 ⟨by rw [← sm.2.1, ← sm.2.2.2.1]; exact cq.pr.listed, (peers_ne a).symm⟩)
        refine b.elim id fun w => List.mem_filter.2 ⟨?_, by simpa using (peers_ne a).symm⟩
        rw [if_pos w]
        have st := cq.stores (by
          rcases cq.shape with q | q | q
          · exact q.2.1
          · have := q.2.1; rw [sm.2.1, last_rs (R := c.U.par P.hd) w.1, sm.2.2.2.1, w.2] at this; exact absurd this (by decide)
          · exact q.2.1) r.sent.round
        rw [← sm.2.1]; exact (List.mem_append.1 cq.static.place).resolve_left (st.2.2 (sm.2.1 ▸ w.1))
      obtain ⟨Q', m2, ρ2, o, ei, et', _⟩ := I0.all_openC h sl ho hr (fun _ e => nomatch e) (fun _ _ _ => (I.msgs ..).2) pj
        (sm.2.1 ▸ cq.static.hon)
      obtain ⟨_, a2, l2, _⟩ := o.sent
      have en2 := (I0.base.twin r.sent a2 ei.symm (et.trans et'.symm)).2.2.2.2.2.2.2 r.sealed l2
      exact r.open I0 (by rw [en2, o.2]; rfl)
    refine ⟨?_, fun hr => ⟨Q, m', ρ', op hr, rfl, et, tl, ef ▸ ev⟩⟩
    by_cases r3 : Q.round = 3
    · exact e3 r3
    · have := (I.logged _ _ _ (op (.inl (by have := r.sent.round; omega))) _ tl).1
      rw [en, et, ← ev] at this; exact this
  · exact (h.not_aside so (by simpa using (List.mem_filter.1 hj).2) as).elim

theorem Ent.fn (I : Inv0 c cur s x σ z) {rid r j v v'} (h : Ent c s x σ rid r j v) (h' : Ent c s x σ rid r j v') : v = v' := by
  obtain ⟨Q, m, ρ, o, a1, a2, a3, rfl⟩ := h; obtain ⟨Q', m', ρ', o', b1, b2, b3, rfl⟩ := h'
  by_cases hx : ρ.x = none
  · have nil : ∀ {Q m ρ}, Open c s x σ Q m ρ → ρ.x = none → m.1.ent = .nil := fun o hx => by
      obtain ⟨_, a, _⟩ := o.sent
      obtain ⟨u, cu, e, _⟩ := a.core
      have := a.round
      rcases cu.shape with q | q | q
      · omega
      · exact absurd hx q.2.2.1
      · rw [e, q.2.2.2.2.2.1]
    obtain ⟨_, ca⟩ := o.core'; obtain ⟨_, cb⟩ := o'.core'
    rw [nil o hx, nil o' ((ca.same_sort I.sound cb (a1.trans b1.symm) (a3.trans b3.symm)).1 hx)]
  · rw [((I.open_same o o' hx (a1.trans b1.symm) (a3.trans b3.symm)).2 (a2.trans b2.symm)).2.1]
theorem lists_unique (I : Inv0 c cur s x σ z) {rid : Y} {hd : Head} {r : Nat} {len : Nat × Nat} {e e' : Id → Vec} (ok : (c.U.par hd).Ok)
    (h : Lists c s x σ rid hd r (c.U.par hd).S (c.U.par hd).f len e) (h' : Lists c s x σ rid hd r (c.U.par hd).S (c.U.par hd).f len e') :
    ∀ j ∈ (c.U.par hd).S, e j = e' j := fitV_ext ok h.2.2 h'.2.2 (fun j hj => (h.1 j hj).fn I (h'.1 j hj)) h.2.1 h'.2.1
theorem last_unique (I : Inv0 c cur s x σ z) {rid : Y} {hd : Head} {a a' : Common} (ok : (c.U.par hd).Ok)
    (h : Last c s x σ rid hd a) (h' : Last c s x σ rid hd a') : a = a' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h; obtain ⟨b1, b2, b3, b4, b5⟩ := h'
  refine common_ext (a1.trans b1.symm) (funext fun j => ?_) (a2.trans b2.symm) (a3.trans b3.symm)
  by_cases m : j ∈ (if hd.kind = .batch then (c.U.par hd).S else (c.U.par hd).places)
  · cases k : hd.kind <;> rw [k] at a5 b5 m <;> dsimp only at a5 b5
    · rw [if_neg (by decide)] at m
      exact lists_unique I ok a5 b5 j (by
        unfold Par.places at m
        rwa [ok.N_nil (by show hd.kind ≠ _; rw [k]; decide) (fun p => by have := k.symm.trans p.1; cases this), List.append_nil] at m)
    · exact lists_unique I ok a5 b5 j (by rwa [if_pos rfl] at m)
    · rw [if_neg (by decide)] at m
      rcases List.mem_append.1 m with m | m
      · exact lists_unique I ok a5.1 b5.1 j m
      · exact fitV_extN ok k a5.2.2.2 b5.2.2.2 (fun j hj => (a5.2.1 j hj).fn I (b5.2.1 j hj)) a5.2.2.1 b5.2.2.1 j m
  · rw [a4 j m, b4 j m]
theorem tagged_all (so : Sound x) (h : Sent c s x P m hs ρ) (hx : ρ.x ≠ none)
    (k : ∀ j ∈ peers c.U P.hd P.i P.round, (c.U.par P.hd).C j = false → ∃ Q m' hs' ρ', Sent c s x Q m' hs' ρ' ∧ Q.i = j ∧ Q.th = P.th) :
    (c.U.par P.hd).hon (c.U.par P.hd).places ≠ [] ∧
      ∀ i ∈ (c.U.par P.hd).hon (listed c.U P.hd P.round), .tagged P.hd ρ.rid i P.round P.th ∈ s.log := by
  obtain ⟨_, co⟩ := h.core'
  refine ⟨List.ne_nil_of_mem (tw_mem_hon.2 ⟨co.static.place, co.static.hon⟩), fun i hi => ?_⟩
  have hi := tw_mem_hon.1 hi
  by_cases e : i = P.i
  · exact e ▸ h.log
  · have n7 : ¬ (P.hd.kind = .reshare ∧ P.round = 7) := fun w => by
      rcases co.shape with q | q | q
      · exact hx q.2.1
      · have := q.2.1; rw [last_rs (R := c.U.par P.hd) w.1, w.2] at this; exact absurd this (by decide)
      · exact hx q.2.1
    obtain ⟨Q, _, _, _, a, b, d⟩ := k i ((peers_listed n7).2 ⟨hi.1, e⟩) hi.2
    obtain ⟨_, cq⟩ := a.core'
    have t := twSame so cq co d
    rw [← t.1, ← t.2.1, ← b, ← t.2.2.2.1, ← d]; exact a.log
theorem Inv0.opens (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (hr : 4 ≤ P.round) : Opens c.U s P.hd ρ.rid := by
  have go : ∀ n {P : RProc K} {u ρ}, Core c s x P u ρ → P.round = n + 4 → Opens c.U s P.hd ρ.rid := fun n => by
    induction n with
    | zero =>
      intro P u ρ h e
      obtain ⟨P0, _, ρ0, _, _, _, c0, _, sl, op, _, nx, a1, _, a3, _, _, _, _, a8⟩ := h.under (by omega)
      obtain ⟨Q, _, _, ρ', rg, en, ei, et⟩ := I.reg_of c0 sl
      obtain ⟨_, cq⟩ := rg.sent.core'
      obtain ⟨t, _, e1, e2, _⟩ := I.base.twinC cq c0 ei et
      have pa := I.partners cq (rg.sealed.allTags I.sound (en ▸ op))
      have ta := tagged_all I.sound rg.sent (e2 ▸ nx) fun j hj o =>
        let ⟨T, _, _, _, k, b⟩ := (twIte.1 (pa j hj)).2 (by rw [o]; decide); ⟨T, _, _, _, k.sent.1, b.1, b.2.1⟩
      rw [listed_eq fun q => by have := q.2; have := t.more.1; omega, ← t.eqs.1, a3, e1, a1] at ta
      exact ⟨ta.1, .inl ⟨_, _, ta.2⟩⟩
    | succ n ih =>
      intro P u ρ h e
      obtain ⟨P0, _, _, _, _, _, c0, _, a1, _, a3, _, _, _, _, _, _, a8⟩ := h.before (by omega)
      exact a1 ▸ a3 ▸ ih c0 (by omega)
  exact go (P.round - 4) h (by omega)
theorem Inv0.tagged_all (I : Inv0 c cur s x σ z) (h : Sent c s x P m hs ρ) (hx : ρ.x ≠ none)
    (k : ∀ j ∈ peers c.U P.hd P.i P.round, (c.U.par P.hd).C j = false → ∃ Q m' hs' ρ', Sent c s x Q m' hs' ρ' ∧ Q.i = j ∧ Q.th = P.th) :
    Opens c.U s P.hd ρ.rid ∧ ∀ i ∈ bearers c.U P.hd, .tagged P.hd ρ.rid i P.round P.th ∈ s.log := by
  have ta := SR.tagged_all I.sound h hx k
  refine ⟨?_, fun i hi => ta.2 i (bearers_listed (let ⟨_, co⟩ := h.core'; co.static.ok) _ hi)⟩
  by_cases r : 4 ≤ P.round
  · exact let ⟨_, co⟩ := h.core'; I.opens co r
  · rw [listed_eq fun q => by have := q.2; omega] at ta; exact ⟨ta.1, .inl ⟨_, _, ta.2⟩⟩
theorem Core.listed (h : Core c s x P u ρ) : P.i ∈ listed c.U P.hd P.round := h.pr.listed
theorem Core.holder (h : Core c s x P u ρ) (k : P.hd.kind = .batch) (hc : P.cs ≠ none) : P.i ∈ (c.U.par P.hd).S := h.pr.holder k hc
theorem Core.keeps (h : Core c s x P u ρ) (hc : P.cs ≠ none) : (c.U.par P.hd).keeps P.i := h.pr.keep.1 hc
theorem Core.pre_ba (h : Core c s x P u ρ) (k : P.hd.kind = .batch) (hc : P.cs = none) : P.round ≤ (c.U.par P.hd).k + 8 := h.pr.pre_ba k hc

def offRun : Tn → Bool | .wListed => true | .acc => true | .gv _ => true | _ => false
theorem Core.tl_run (C : Core c s x P u ρ) {nm j} (h : (nm, j) ∈ ρ.tl) : offRun nm = false := by
  have g : ∀ {Q : RProc K} {a}, (nm, j) ∈ toG c.U Q a → nm = a := fun h => by
    obtain ⟨_, _, e⟩ := List.mem_map.1 h
    exact (congrArg Prod.fst e).symm
  cases C with
  | first => cases h
  | run =>
    obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    cases e
    rw [alone_newTags] at ht
    unfold Par.newTags at ht
    split at ht
    · rename_i e
      split at ht
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 ht
        unfold Par.lst Par.lstP at e
        repeat' split at e
        all_goals (cases e <;> rfl)
      · cases ht
    · cases ht
  | pass =>
    dsimp only at h; split at h
    · cases h
    · rw [g h]; rfl
  | _ => rw [g h]; rfl
/-- Tags under the names of phases and disputes come from no round of a run. -/
theorem Inv0.echo_aside {c : Cx} {cur} {s : RWorld K} {x σ z} (I : Inv0 c cur s x σ z) {k nm i j th v u}
    (h : look x.1.priv (k, .echo nm i j th v) = some u) (hn : nm = .wListed ∨ nm = .acc ∨ ∃ L, nm = .gv L) : Aside c s x σ k nm i j th v :=
  (I.echo _ _ _ _ _ _ _ h).resolve_left fun ⟨_, _, _, _, kn, _, _, tl, _⟩ => by
    obtain ⟨_, co⟩ := kn.sent.1.core'
    have := co.tl_run tl
    rcases hn with rfl | rfl | ⟨_, rfl⟩ <;> cases this

end E2E.SR
