import LedgerRules.OrderEndsBytes
import LedgerRules.SlotOrderCore
import LedgerRules.AnyOrderReruns
import LedgerRules.SortBuiltSlot
/-! Loc and reruns for honest classes, on the refusing core and the node, any slot with the two laws; orders with ends. -/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LedgerRules.Law.EndedOrderLaw
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.Criterion.TwoOrders.BlindTight LedgerRules.Criterion.UnseenMerges LedgerRules.Priv LedgerRules.Sort List
structure Dl (P : Par) (Hs : Hist) : Type 1 where
  ok : P.Ok
  vt : P.vt = .empty
  hl : PLaw P Hs EndsFree
  lw : TwoOrders.BlindTight.TagSlotCore.LLaw P (nrm P Hs) EndsFree
variable {P : Par} {Hs : Hist} {em : Bool} {accts : List Acct} {roles : List Role} {D : Design} {mde : Mode} {B : List Ev → Bool}
section
structure GP (J : Doc Term → Prop) (u : Criterion.PlanWorlds.KP P Hs accts roles) (p : Play D accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  len : p.ms.length = u.ms.length ∧ p.w.view.length = u.ms.length
  inp : ∀ (k : Nat) a b, u.ms[k]? = some a → p.ms[k]? = some b → TI u.lt P a.input b.input ∧ ¬ J a.input ∨
    J a.input ∧ ∃ t c st, a.input = .tup 3 [t, dBlk (RefuseUnsorted.junk :: c), st] ∧ b.input = .tup 3 [t, bS u.lt P c, st]
  ent : ∀ (k : Nat) e d, u.x[k]? = some e → p.w.view.reverse[k]? = some d → TE u.lt P (Criterion.PlanWorlds.inp u k) e (Criterion.PlanWorlds.ent u k) d ∧ ¬ J (Criterion.PlanWorlds.inp u k) ∨
    J (Criterion.PlanWorlds.inp u k) ∧ ∃ t c st, Criterion.PlanWorlds.inp u k = .tup 3 [t, dBlk (RefuseUnsorted.junk :: c), st] ∧ Criterion.PlanWorlds.ent u k = .list [t, dBlk (RefuseUnsorted.junk :: c)] ∧ d = .list [t, bS u.lt P c]
variable {J J' : Doc Term → Prop} {u v : Criterion.PlanWorlds.KP P Hs accts roles} {p q : Play D accts roles}
theorem GP.back (a : GP J u p) (b : GP J' v q) (x : v.x = u.x) (n : v.ms.map Move.input = u.ms.map Move.input) (j : ∀ i ∈ u.ms.map Move.input, J i ↔ J' i)
    (w : ∀ l, StrictTotal l → v.w.view.map (·.wire l) = u.w.view.map (·.wire l)) :
    q.ms.map Move.input = p.ms.map Move.input ∧ ∀ l, StrictTotal l → q.w.view.map (·.wire l) = p.w.view.map (·.wire l) := by
  have ln : v.ms.length = u.ms.length := by simpa using congrArg length n
  refine ⟨ext_getElem (by simp [a.len.1, b.len.1, ln]) fun k h h' => ?_, fun l t => reverse_inj.1 (ext_getElem (by simp [a.len.2, b.len.2, ln]) fun k h h' => ?_)⟩
  · simp only [length_map] at h h'; simp only [getElem_map]
    have k1 : k < u.ms.length := a.len.1 ▸ h'; have k2 : k < v.ms.length := ln ▸ k1
    have e : v.ms[k].input = u.ms[k].input := by simpa [k1, k2] using congrArg (·[k]?) n
    have j := j _ (mem_map_of_mem (getElem_mem k1))
    have A := a.inp k _ _ (getElem?_eq_getElem k1) (getElem?_eq_getElem h'); have B := b.inp k _ _ (getElem?_eq_getElem k2) (getElem?_eq_getElem h)
    rw [e] at B
    rcases A with A | ⟨A, _, _, _, a1, a2⟩ <;> rcases B with B | ⟨B, _, _, _, b1, b2⟩
    · exact pr_eq.1 ((ti_iff B.1 A.1).1 (pr_eq.2 rfl))
    · exact absurd (j.2 B) A.2
    · exact absurd (j.1 A) B.2
    · obtain ⟨rfl, rfl, rfl⟩ := jinj (a1.symm.trans b1); rw [a2, b2, bS_lt v.lt u.lt]
  · simp only [← map_reverse, length_map] at h h'; simp only [← map_reverse, getElem_map]
    have k1 : k < u.ms.length := by simpa [a.len.2] using h'
    have k2 : k < v.ms.length := ln ▸ k1
    have e : Criterion.PlanWorlds.inp v k = Criterion.PlanWorlds.inp u k := by rw [Criterion.PlanWorlds.inp, n]; rfl
    have j := j _ (mem_of_getElem? (Criterion.PlanWorlds.RigidPlain.inp_get k1))
    obtain ⟨ev, y⟩ : ∃ ev, u.x[k]? = some ev := ⟨_, getElem?_eq_getElem (Criterion.PlanWorlds.lens.1 ▸ k1)⟩
    have A := a.ent k _ _ y (getElem?_eq_getElem h'); have B := b.ent k _ _ (x ▸ y) (getElem?_eq_getElem h)
    have kv := Criterion.PlanWorlds.WireOrder.kind k2 (x ▸ y)
    rw [e] at B kv
    rcases A with A | ⟨A, _, _, _, a1, _, a2⟩ <;> rcases B with B | ⟨B, _, _, _, b1, _, b2⟩
    · refine pr_eq.1 ((te_any t (fun _ _ _ _ r s => by rw [c2_eq r, c2_eq s]) (te_lt l B.1) (te_lt l A.1) kv (Criterion.PlanWorlds.WireOrder.kind k1 y) (pr_eq.2 rfl)).1 (pr_eq.2 ?_))
      have := congrArg (fun z => z.reverse.getD k .nil) (w l t)
      simp only [← map_reverse] at this
      exact (getD_hom (Doc.wire l) _ k .nil).symm.trans (this.trans (getD_hom (Doc.wire l) _ k .nil))
    · exact absurd (j.2 B) A.2
    · exact absurd (j.1 A) B.2
    · obtain ⟨rfl, rfl, rfl⟩ := jinj (a1.symm.trans b1); rw [a2, b2, bS_lt v.lt u.lt]
variable {Q : Term → Prop} {lt : Term → Term → Bool}
theorem GP.rerun (d : Dl P Hs) (a : GP J u p) (t : StrictTotal lt) (k0 : ends u.lt) (k1 : ends lt) (g : TwoOrders.Agree Q u.lt lt)
    (hw : DQ Q (p.seen 1)) (hq : PaymentKeys.calm p.x = true) :
    ∃ v : Criterion.PlanWorlds.KP P Hs accts roles, v.lt = lt ∧ v.act = u.act ∧ v.x = u.x ∧ v.ms.map Move.input = u.ms.map Move.input ∧
      (∀ mde, fair mde v.w = fair mde u.w) ∧ ∀ l, StrictTotal l → v.w.view.map (·.wire l) = u.w.view.map (·.wire l) := by
  rw [a.ev.1] at hq
  refine TwoOrders.BlindTight.TagSlotCore.rerunQ d.ok d.vt d.hl d.lw u (calm_disk hq) t ⟨k0, fun _ _ _ => nofun⟩ ⟨k1, fun _ _ _ => nofun⟩ g (fun ⟨e, d⟩ m => ?_) fun m h => ?_
  · obtain ⟨k, m⟩ := mem_iff_getElem?.1 m; rw [getElem?_tail] at m; obtain ⟨m1, m2⟩ := getElem?_zip_eq_some.1 m
    have l1 : u.w.ev.length = u.ms.length := by simpa [Play.x] using (Criterion.PlanWorlds.lens (p := u)).1
    have l2 := (Criterion.PlanWorlds.lens (p := u)).2; have l3 := a.len.2; have k1 := (List.getElem?_eq_some_iff.1 m2).1
    obtain ⟨s, z⟩ : ∃ s, p.w.view[k + 1]? = some s := ⟨_, getElem?_eq_getElem (by omega)⟩
    have w : DQ Q s := fun x y => hw x (seen_out (mem_of_getElem? (getElem?_tail.trans z)) y)
    have rv : ∀ {α} {l : List α}, l.length = u.ms.length → l.reverse[u.ms.length - 1 - (k + 1)]? = l[k + 1]? := fun e => by
      rw [getElem?_reverse (by omega)]; congr 1; omega
    have A := a.ent _ e s ((rv l1).trans m1) ((rv l3).trans z)
    rw [show Criterion.PlanWorlds.ent u _ = d by rw [Criterion.PlanWorlds.ent, getD_eq_getElem?_getD, rv l2, m2]; rfl] at A
    generalize Criterion.PlanWorlds.inp u _ = i at A
    show CD _ e d; unfold CD; split
    · rintro _ _ _ y _ rfl
      rcases A with ⟨A, _⟩ | ⟨_, _, _, _, _, A, _⟩
      · generalize hd : Doc.cons _ _ = d at A; cases A with
        | same h => exact h.elim
        | send => cases (Laws.pack ..).1 (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj hd).2).2).2).1
                  exact pq_of g (dq_cons.1 (dq_cons.1 (dq_cons.1 (dq_cons.1 w).2).2).2).1
        | _ => cases hd
      · cases A
    · rintro _ _ y _ rfl
      rcases A with ⟨A, _⟩ | ⟨_, _, _, _, _, A, _⟩
      · generalize hd : Doc.list _ = d at A; cases A with
        | same h => exact h.elim
        | mine => cases RefuseUnsorted.blk_inj (a := y) (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj hd).2).2).1
                  exact fun k m => pq_of g (dq_dl.1 (dq_cons.1 (dq_cons.1 (dq_cons.1 w).2).2).1 k m)
      · cases A
    · trivial
  · obtain ⟨e, me, ke⟩ := kinds u.ms.reverse (by rw [reverse_reverse]; exact u.ok) m (mem_reverse.2 h)
    have me : e ∈ u.x := mem_reverse.2 me
    have := ke ▸ calm_kind hq e me
    cases m <;> first | trivial | simp [TwoOrders.kindM] at this
end
def LocS (D : Design) (accts : List Acct) (roles : List Role) (B : List Ev → Bool) : Prop := ∀ (p : Play D accts roles) (lt : Term → Term → Bool), B p.x = true → StrictTotal lt →
  ends p.lt → ends lt → (∀ a b, a ∈ (p.seen 1).words → b ∈ (p.seen 1).words → lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ (∀ mde, fair mde q.w = fair mde p.w) ∧ q.seen 1 = p.seen 1 ∧
    ∀ o, StrictTotal o → q.w.view.map (·.wire o) = p.w.view.map (·.wire o)
theorem LocS.loc [Keys D] (h : LocS D accts roles B) (mde) : Loc D accts roles mde B fun _ _ => False := fun p lt g0 t k ag =>
  let g := (gdE_iff.1 g0).1; let ⟨q, a, b, x, f, r⟩ := h p lt (Bool.and_eq_true_iff.1 g).2 t (gdE_iff.1 g0).2 k fun a b x y => ag a b (.inl x) (.inl y)
  ⟨q, a, b, x, gdE_iff.2 ⟨(good_eq x (f mde) (by simpa using dlist_inj (Doc.cons.inj r.1).1)).trans g, a ▸ k⟩, r⟩
/-- on the device: requests fix events and class, under every order with ends -/
structure Tw (P Hs) (mde : Mode) (B : List Ev → Bool) : Prop where
  cls : ∀ x, B x = true → PaymentKeys.calm x = true
  eq : ∀ accts roles (p r : Criterion.PlanWorlds.KP P Hs accts roles), ends p.lt → ends r.lt → p.good mde B = true → r.act = p.act → r.x = p.x ∧ (r.named = true → r.good mde B = true)
  ex : ∀ accts roles (p : Criterion.PlanWorlds.KP P Hs accts roles), ends p.lt → p.good mde B = true → ∀ lt, StrictTotal lt → ends lt →
    ∃ r : Criterion.PlanWorlds.KP P Hs accts roles, r.lt = lt ∧ r.act = p.act ∧ r.ms.map Move.input = p.ms.map Move.input
theorem loc_of (d : Dl P Hs) {C : List Ev → Bool} {J : (Term → Term → Bool) → Doc Term → Prop} (f : ∀ x, B x = true → PaymentKeys.calm x = true)
    (s1 : ∀ p : Play D accts roles, C p.x = true → ∃ u : Criterion.PlanWorlds.KP P Hs accts roles, GP (J u.lt) u p ∧ ∀ v : Criterion.PlanWorlds.KP P Hs accts roles, v.x = u.x → v.ms.map Move.input = u.ms.map Move.input →
      (∀ a ∈ (p.seen 1).words, ∀ b ∈ (p.seen 1).words, v.lt a b = u.lt a b) → (∀ i ∈ u.ms.map Move.input, J u.lt i ↔ J v.lt i) ∧ ∃ q : Play D accts roles, GP (J v.lt) v q) :
    LocS D accts roles (fun x => B x && C x) := fun p lt g t k0 k1 ag => by
  obtain ⟨b, c⟩ := Bool.and_eq_true_iff.1 g
  obtain ⟨u, a, k⟩ := s1 p c; rw [a.lt] at ag k0
  obtain ⟨v, rfl, v1, v2, v3, v4, v5⟩ := a.rerun (Q := fun x => x ∈ (p.seen 1).words) d t k0 k1 ag (fun _ => id) (f _ b)
  have ag' := fun a x b y => ag a b x y
  obtain ⟨j, q, e⟩ := k v v2 v3 ag'
  obtain ⟨n, w⟩ := a.back e v2 v3 j v5
  have x := e.ev.1.trans (v2.trans a.ev.1.symm)
  exact ⟨q, e.lt, e.ev.2.1.trans (v1.trans a.ev.2.1.symm), x, fun mde => by rw [e.ev.2.2, v4, a.ev.2.2], seen_eq n (w _ q.ord) (by rw [e.lt, a.lt]; exact ag'), w⟩
variable {u : Criterion.PlanWorlds.KP P Hs accts roles}
theorem gp_V {p : Criterion.PlanWorlds.WireOrder.RefusingCore.SP P Hs em accts roles} (a : Criterion.PlanWorlds.WireOrder.RefusingCore.Pair u p) : GP (fun i => ¬ RefuseUnsorted.Srt u.lt P em i) u p := ⟨a.lt, a.ev, a.len,
  fun k x y b c => (a.inp k x y b c).imp (fun h => ⟨h.1, not_not.2 h.2⟩) fun ⟨_, _, _, h, e, f⟩ => ⟨by rw [e, srt_iff, RefuseUnsorted.srt_junk h]; exact nofun, _, _, _, e, f⟩,
  fun k x y b c => (a.ent k x y b c).imp (fun h => ⟨h.1, not_not.2 h.2⟩) fun ⟨_, _, _, h, e, f⟩ => ⟨by rw [e, srt_iff, RefuseUnsorted.srt_junk h]; exact nofun, _, _, _, e, f⟩⟩
theorem GP.nil {J} {p : Play D accts roles} (a : GP J u p) : (∀ m ∈ u.ms, m.input = .nil) ↔ ∀ m ∈ p.ms, m.input = .nil := by
  have ti : ∀ {l x y}, TI l P x y → (x = .nil ↔ y = .nil) := fun h => by cases h <;> first | rfl | exact ⟨nofun, nofun⟩
  have k : ∀ (k : Nat) x y, u.ms[k]? = some x → p.ms[k]? = some y → (x.input = .nil ↔ y.input = .nil) := fun k x y b c =>
    (a.inp k x y b c).elim (ti ·.1) fun ⟨_, _, _, _, e, f⟩ => by rw [e, f]; exact ⟨nofun, nofun⟩
  refine ⟨fun h m i => ?_, fun h m i => ?_⟩ <;> obtain ⟨j, l, rfl⟩ := getElem_of_mem i
  · exact (k j _ _ (getElem?_eq_getElem (a.len.1 ▸ l)) (getElem?_eq_getElem l)).1 (h _ (getElem_mem _))
  · exact (k j _ _ (getElem?_eq_getElem l) (getElem?_eq_getElem (a.len.1.symm ▸ l))).2 (h _ (getElem_mem _))
variable (d : Dl P Hs) (em mde accts roles)
include d
theorem loc_V (f : ∀ x, B x = true → PaymentKeys.calm x = true) : LocS (designVH P Hs em) accts roles (cook em B) :=
  loc_of (C := RefuseUnsorted.uncut em) (J := fun l i => ¬ RefuseUnsorted.Srt l P em i) d f fun p c => by
  have s := Criterion.PlanWorlds.WireOrder.RefusingCore.sim (em := em) d.ok d.vt d.hl accts roles; obtain ⟨u, a⟩ := s.1 p c
  refine ⟨u, gp_V a, fun v x n g => ?_⟩
  have key : ∀ i ∈ u.ms.map Move.input, (RefuseUnsorted.Srt u.lt P em i ↔ RefuseUnsorted.Srt v.lt P em i) ∧ RefuseUnsorted.okF v.lt P em i := fun i m => by
    obtain ⟨k, m⟩ := mem_iff_getElem?.1 m; obtain ⟨z, y, t⟩ := a.ins.get m
    have w := seen_in (mem_of_getElem? y)
    have sb : ∀ {t b st}, z = .tup 3 [t, bS u.lt P b, st] → RefuseUnsorted.srt v.lt P em b = RefuseUnsorted.srt u.lt P em b := fun e => by
      subst e; have s := fun x m => w ((DSub.r _ (.r _ (.l _ .rfl))).words (a := x) m); exact srt_ag fun x a y b => g x (s x a) y (s y b)
    rcases t with ⟨t, r⟩ | ⟨_, b, _, h, rfl, e⟩
    · have : RefuseUnsorted.Srt v.lt P em i := by
        cases t with
        | same h => exact .inl h
        | forge => exact srt_iff.2 ((sb rfl).trans (srt_iff.1 r))
        | offer =>
          have s := fun x m => w ((DSub.r _ (.l _ .rfl)).words (a := x) m)
          exact .inr (.inr ⟨_, _, rfl, dor_ag u.ord v.ord (fun x a y b => g x (s x a) y (s y b)) (dor_if r)⟩)
      exact ⟨iff_of_true r this, fun _ _ _ e => .inl (srt_iff.1 (e ▸ this)), fun _ _ e => dor_if (e ▸ this)⟩
    · have h' := (sb e).trans h
      exact ⟨by rw [srt_iff, srt_iff, RefuseUnsorted.srt_junk h, RefuseUnsorted.srt_junk h'], fun _ _ _ e => .inr ⟨b, h', (RefuseUnsorted.blk_inj (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj e).2).2).1).symm⟩, fun _ _ e => by cases e⟩
  obtain ⟨q, e⟩ := s.2 v (x ▸ a.ev.1 ▸ c) fun m h => (key _ (n ▸ mem_map_of_mem h)).2
  exact ⟨fun i m => not_congr (key i m).1, q, gp_V e⟩
theorem loc_N (f : ∀ x, B x = true → PaymentKeys.calm x = true) : LocS (node P (nrm P Hs) em none) accts roles (chain roles (cook em B)) := fun p lt g t k0 k1 ag => by
  have s := Criterion.PlanWorlds.WireOrder.NodeModel.sim (em := em) d.ok d.vt d.hl accts roles; obtain ⟨g, c⟩ := dk_of g; obtain ⟨u, a⟩ := s.1 p c
  rw [a.seen, a.lt] at ag
  obtain ⟨v, v0, v1, v2, v3, v4, v5⟩ := loc_V em accts roles d f u lt (a.ev.1 ▸ g) t (a.lt ▸ k0) k1 ag
  obtain ⟨q, e⟩ := s.2 v (v2 ▸ a.ev.1 ▸ c)
  exact ⟨q, e.lt.trans v0, e.ev.2.1.trans (v1.trans a.ev.2.1.symm), e.ev.1.trans (v2.trans a.ev.1.symm), fun mde => by rw [e.ev.2.2, v3, a.ev.2.2],
    by rw [e.seen, a.seen, v4], by rw [e.view, a.view]; exact v5⟩
omit d in
/-- honest runs: requests fix events and class, and runs with nil inputs run under every strict order with ends -/
def AnyOrd (D : Design) (mde : Mode) (B : List Ev → Bool) (accts : List Acct) (roles : List Role) : Prop := ∀ p : Play D accts roles, p.good mde B = true → ends p.lt →
  (∀ r : Play D accts roles, r.act = p.act → ends r.lt → r.x = p.x ∧ (r.named = true → r.good mde B = true)) ∧
  ((∀ m ∈ p.ms, m.input = .nil) → ∀ lt, StrictTotal lt → ends lt → ∃ r : Play D accts roles, r.lt = lt ∧ r.act = p.act ∧ ∀ m ∈ r.ms, m.input = .nil)
theorem any_V (t : Tw P Hs mde B) : AnyOrd (designVH P Hs em) mde (cook em B) accts roles := fun p g k0 => by
  have s := Criterion.PlanWorlds.WireOrder.RefusingCore.sim (em := em) d.ok d.vt d.hl accts roles
  obtain ⟨g, c⟩ := good_and.1 g; obtain ⟨u, a⟩ := s.1 p c; rw [a.good] at g
  refine ⟨fun r e k1 => ?_, fun i lt o k1 => ?_⟩
  · have c' := (RefuseUnsorted.one_act e).trans c; obtain ⟨v, b⟩ := s.1 r c'
    obtain ⟨x, y⟩ := t.eq _ _ u v (a.lt ▸ k0) (b.lt ▸ k1) g (b.ev.2.1.symm.trans (e.trans a.ev.2.1))
    exact ⟨b.ev.1.trans (x.trans a.ev.1.symm), fun n => good_and.2 ⟨b.good ▸ y ((named_lr b.ins fun f x s h => h.elim (ti_nm f x s ·.1) fun ⟨_, _, _, _, e, e'⟩ => e ▸ e' ▸ rfl).symm.trans n), c'⟩⟩
  · obtain ⟨v, rfl, e, n⟩ := t.ex _ _ u (a.lt ▸ k0) g lt o k1; obtain ⟨x, y⟩ := t.eq _ _ u v (a.lt ▸ k0) k1 g e
    have z : ∀ m ∈ v.ms, m.input = .nil := fun m h => let ⟨y, k, q⟩ := mem_map.1 (n ▸ mem_map_of_mem (f := Move.input) h); q ▸ (gp_V a).nil.2 i y k
    obtain ⟨q, b⟩ := s.2 v (x ▸ a.ev.1 ▸ c) fun m h => by rw [z m h]; exact ⟨nofun, nofun⟩
    exact ⟨q, b.lt, b.ev.2.1.trans (e.trans a.ev.2.1.symm), (gp_V b).nil.1 z⟩
theorem any_N (t : Tw P Hs mde B) : AnyOrd (node P (nrm P Hs) em none) mde (chain roles (cook em B)) accts roles := node_eq em roles B ▸ fun p g k0 => by
  have s := Criterion.PlanWorlds.WireOrder.NodeModel.sim (em := em) d.ok d.vt d.hl accts roles
  have nl : ∀ {u p}, Criterion.PlanWorlds.WireOrder.NodeModel.Pair (P := P) (Hs := Hs) (em := em) (accts := accts) (roles := roles) u p → ((∀ m ∈ u.ms, m.input = .nil) ↔ ∀ m ∈ p.ms, m.input = .nil) := fun a => by
    rw [← forall_mem_map (f := Move.input) (P := (· = .nil)), ← forall_mem_map (f := Move.input) (P := (· = .nil)), a.inp]
  obtain ⟨g, c⟩ := good_and.1 g; obtain ⟨u, a⟩ := s.1 p c; rw [a.good] at g; have h := any_V em accts roles mde d t u g (a.lt ▸ k0)
  refine ⟨fun r e k1 => ?_, fun i lt o k1 => ?_⟩
  · have c' := (NearestNode.one_act e).trans c; obtain ⟨v, b⟩ := s.1 r c'
    obtain ⟨x, y⟩ := h.1 v (b.ev.2.1.symm.trans (e.trans a.ev.2.1)) (b.lt ▸ k1)
    exact ⟨b.ev.1.trans (x.trans a.ev.1.symm), fun n => good_and.2 ⟨b.good ▸ y ((named_same b.inp).symm.trans n), c'⟩⟩
  · obtain ⟨v, rfl, e, z⟩ := h.2 ((nl a).2 i) lt o k1
    obtain ⟨q, b⟩ := s.2 v ((h.1 v e k1).1 ▸ a.ev.1 ▸ c)
    exact ⟨q, b.lt, b.ev.2.1.trans (e.trans a.ev.2.1.symm), (nl b).1 z⟩
end LedgerRules.Law.EndedOrderLaw
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot LedgerRules.ChainCircuits LedgerRules.BuiltQuadSlot LedgerRules.Criterion.PlanWorlds.PackKeyWords LedgerRules.Priv.TallyMatch List
open LedgerRules.Criterion.PaymentKeys hiding OW PkO inp_rel pkO_K
open LedgerRules.Criterion.TwoOrders hiding alt_eq blind2_K fineCell_K
open LedgerRules.Priv.DeliverySim hiding Fol Same Dials pasF tally_gives_verdict verdict_pub
open LedgerRules.Priv.DeliverySim.QuadFileSlot
variable [Dm] {P : Par} {two : Bool} {R : Nat} {g : CoreLeakView.Dial} (h : P.QuadOk two false Dm.d Dm.m R) (D : DialOk g P)
  (dl : ∀ lt, StrictTotal lt → ends lt → Dials g lt P two R) {mde : Mode}
include h D dl
theorem twQuad {B : List Ev → Bool} (m : ∀ x, B x = true → inPas g x = true) (hp : ∀ x, B x = true → P.pend = false ∨ onces g x.reverse = true) : Law.EndedOrderLaw.Tw P (hx P two R) mde B := by
  have l := hQuad_plaw h.ok h.start
  have k : PkO P (hx P two R) := pkO_K (by rw [h.live.vt]; rfl)
  have oQ : ∀ {lt}, ends lt → EndsFree (symOps lt) := fun e => ⟨e, fun _ _ _ => nofun⟩
  have gd : ∀ {accts roles} {p : KP P (hx P two R) accts roles}, p.good mde B = true → fair mde p.w = true ∧ B p.x = true ∧ inPas g p.x = true := fun e => by
    simp only [Play.good, Bool.and_eq_true] at e; exact ⟨e.1.1.1, e.2, m _ e.2⟩
  have on : ∀ {accts roles} {p : KP P (hx P two R) accts roles}, p.good mde B = true → P.pend = false ∨ onces g p.w.ev = true := fun e => by
    have := hp _ (gd e).2.1; rwa [Play.x, reverse_reverse] at this
  have tw := fun {accts roles} (p : KP P (hx P two R) accts roles) kp (e : p.good mde B = true) => twin_H h.ok h.live.vt l bloQuad
    (fun lt t kl => verd_at (c := QuadFileSlot.cD lt P two R) (A := P.pend = false) fun _ _ _ _ _ => verdict_pub D (dl lt t kl.1)) p (oQ kp)
    (fun z y s => let k := inA_of (gd e).2.2 z y s; ⟨k.1, k.2.1, k.2.2, (on e).imp_right fun b => by rw [onces, once_req]; exact onces_suf s b⟩) (fairAny (gd e).1)
  refine ⟨fun x e => (inPas_cls (m x e)).1, fun _ _ p r kp kr e a => ?_,
    fun _ _ p kp e lt t kl => (tw p kp e).2 (fun j x u => (((k _ _ p (inPas_cls (gd e).2.2).1 (inPas_cls (gd e).2.2).2).2.2 j).2 x u).2) lt t (oQ kl)⟩
  have t := (tw p kp e).1 r (oQ kr) a
  exact ⟨t.1, fun n => by rw [← e, Play.good, Play.good, t.1, t.2.1, taped, taped, reverse_inj.1 t.1, n, (good_fair e).2.2.1]⟩
end LedgerRules.Criterion.PlanWorlds
