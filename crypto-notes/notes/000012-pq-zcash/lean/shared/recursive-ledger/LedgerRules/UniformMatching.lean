import LedgerRules.PassiveMatchParts
import LedgerRules.SlotPassiveTwins
import LedgerRules.PaymentKeyOrder
import LedgerRules.SlotPrivacyNotions
/-! Any slot: one matching for all orders of a class; twins. -/
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.TwoOrders List
variable {D : Design} {ok : Ords} {mde : Mode} {A : List Ev → Bool} {L : Leak}
variable (D ok mde A L) in
def UniformO : Prop := ∀ accts roles (p q : Play D accts roles), ok p.lt → ok q.lt → p.good mde A = true → q.good mde A = true →
  LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ S, BiU S ∧
  ∀ r : Play D accts roles, ok r.lt → r.act = p.act → r.good mde A = true → OEq p.lt r.lt (p.seen 0) (r.seen 0) →
    ∀ lt, StrictTotal lt → ok lt → OrdPair r.lt lt (C2 S) → ∃ r' : Play D accts roles, r'.lt = lt ∧ r'.act = q.act ∧ r'.x = q.x ∧
      r'.good mde A = true ∧ PR (C2 S) (r.seen 0) (r'.seen 0)
variable (D ok mde A L) in
/-- Whole for orders of a class -/
def WholeO : Prop := ∀ accts roles (p q : Play D accts roles), ok p.lt → ok q.lt → p.good mde A = true → q.good mde A = true →
  LeakEq (L roles p.x) (L roles q.x) → p.ms.length = q.ms.length → (∀ m ∈ p.ms, m.input = .nil) → (∀ m ∈ q.ms, m.input = .nil) →
  ∃ r : Play D accts roles, ok r.lt ∧ r.act = q.act ∧ r.x = q.x ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0)
theorem UniformO.law (h : UniformO D ok mde A L) (k : Keeps ok) (a : Admit D) (nd : ∀ x, A x = true → noDisk x = true) :
    PrivOnO D ok mde A L ∧ CountO D ok mde A L := by
  have fr : ∀ {accts roles} {p q : Play D accts roles}, ok p.lt → ok q.lt → p.good mde A = true → q.good mde A = true →
      LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ S, BiU S ∧ ∀ r : Play D accts roles, ok r.lt → r.act = p.act →
      r.good mde A = true → OEq p.lt r.lt (p.seen 0) (r.seen 0) → ∃ d, FrO ok mde A L p q d ∧ PR (C2 S) (r.seen 0) d := fun kp kq g g' l e => by
    obtain ⟨S, u, z⟩ := h _ _ _ _ kp kq g g' l e
    refine ⟨S, u, fun r kr a b c => ?_⟩
    obtain ⟨r', e1, e2, e3, e4, m⟩ := z r kr a b c _ (pull_ord r.ord (back S)) (k _ S u kr) (pull_ord2 u)
    exact ⟨_, ⟨r', e1 ▸ k _ S u kr, e2, e4, congrArg _ e3, oeq_trans c (oeq_of u (e1 ▸ pull_ord2 u) m), rfl⟩, m⟩
  refine ⟨fun accts roles p q kp kq g g' l => ⟨fun e => ?_, a accts roles p q (nd _ (Bool.and_eq_true_iff.1 g).2) (nd _ (Bool.and_eq_true_iff.1 g').2)⟩,
    fun _ _ p q kp kq g g' l e => ?_⟩ <;> obtain ⟨S, u, z⟩ := fr kp kq g g' l e
  · obtain ⟨_, ⟨r, x0, x1, x2, x3, x4, _⟩, _⟩ := z p kp rfl g oeq_refl
    exact ⟨r, x0, x1, x2, x3 ▸ l, x4⟩
  · have f : ∀ d, FrO ok mde A L p p d → FrO ok mde A L p q (dmap (back (flip S)) d) ∧ d = dmap (back S) (dmap (back (flip S)) d) := by
      rintro _ ⟨r, kr, a, b, _, c, rfl⟩
      obtain ⟨d, x, m⟩ := z r kr a b c
      rw [← pr_back u.flip (m.flip.mono fun _ _ _ _ z => Cl.flip z)]; exact ⟨x, pr_back u m⟩
    exact ⟨_, fun d x => (f d x).1, fun d d' x y e => by rw [(f d x).2, (f d' y).2, e]⟩
end LedgerRules.PassiveSlot
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot LedgerRules.ChainCircuits LedgerRules.Criterion.PlanWorlds.PackKeyWords List
open LedgerRules.Criterion.PaymentKeys hiding OW PkO inp_rel
open LedgerRules.Criterion.TwoOrders hiding alt_eq blind2_K fineCell_K
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {ok : Ords}
variable (P Hs ok) in
structure PasParts (mde : Mode) (B : List Ev → Bool) (L : Leak) (Same : ∀ {accts roles}, KP P Hs accts roles → KP P Hs accts roles → Prop) : Prop where
  pk : PkO P Hs
  cls : ∀ x, B x = true → calm x = true ∧ noHk x = true
  eq : ∀ accts roles (p r : KP P Hs accts roles), ok p.lt → ok r.lt → p.good mde B = true → r.act = p.act → r.x = p.x ∧ (r.named = true → r.good mde B = true) ∧ Same r p ∧
    ∀ (j : Nat) e, p.x[j]? = some e → ordEv e = true → ow (ent r j) = ow (ent p j)
  ex : ∀ accts roles (p : KP P Hs accts roles), ok p.lt → p.good mde B = true → ∀ lt, StrictTotal lt → ok lt →
    ∃ r : KP P Hs accts roles, r.lt = lt ∧ r.act = p.act ∧ r.ms.map Move.input = p.ms.map Move.input
  pas : ∀ accts roles (p q : KP P Hs accts roles), ok p.lt ∧ p.good mde B = true → ok q.lt ∧ q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) →
    p.ms.length = q.ms.length → ∃ S, BiU S ∧ LR (DP fun a b => C2 S a b ∨ ∃ l, a = .h DomainTagNumber.an l) p.w.view q.w.view ∧
      ∀ r r' : KP P Hs accts roles, ok r.lt ∧ r.good mde B = true → ok r'.lt ∧ r'.good mde B = true → r.x = p.x → r'.x = q.x → Same r p → Same r' q →
        OrdPair r.lt r'.lt (C2 S) → LR (DP (C2 S)) r.w.view r'.w.view
theorem PasParts.uniform {mde B L Same} (h : PasParts P Hs ok mde B L Same) : UniformO (designH P Hs) ok mde B L := by
  intro accts roles p q kp kq g g' l e
  obtain ⟨S, u, s0, s⟩ := h.pas _ _ p q ⟨kp, g⟩ ⟨kq, g'⟩ l (by simpa using (seen_inp (oeq_pr e)).1)
  obtain ⟨c, n⟩ := h.cls _ (Bool.and_eq_true_iff.1 g).2
  refine ⟨S, u, fun r kr a b o lt t kl od => ?_⟩
  obtain ⟨r', rfl, a', i'⟩ := h.ex _ _ q kq g' lt t kl
  obtain ⟨x, _, sm, w⟩ := h.eq _ _ p r kp kr g a; obtain ⟨x', b', sm', _⟩ := h.eq _ _ q r' kq kl g' a'
  replace b' := b' (named_of g' i')
  have i : p.ms.map Move.input = r.ms.map Move.input := dlist_inj ((pr_list.2 (inp_rel (T := Eq) h.pk c n lens.2 (Nat.zero_le _) o
    fun j ev y z => w j ev y z ▸ ⟨rfl, fun _ _ _ u v => .inl (.base (Option.some.inj (u.symm.trans v)))⟩)).mono fun _ _ _ _ => c2_eq).eq
  refine ⟨r', rfl, a', x', b', .cons ?_ (pr_list.2 ((s r r' ⟨kr, b⟩ ⟨kl, b'⟩ x x' sm sm' od).map fun _ _ => wire_pr t od))⟩
  rw [List.append_nil, List.append_nil, ← i, i']
  exact pr_list.2 (inp_rel h.pk c n lens.2 (Nat.le_refl _) e fun j _ _ _ => dp_ow (s0.rev.getD .nil j))
theorem PasParts.whole {mde B L Same} (h : PasParts P Hs ok mde B L Same) (k : Keeps ok) : WholeO (designH P Hs) ok mde B L := by
  intro a C p q kp kq g g' l n i i'
  obtain ⟨S, u, _, s⟩ := h.pas _ _ p q ⟨kp, g⟩ ⟨kq, g'⟩ l n
  obtain ⟨r, e, b, c⟩ := h.ex a C q kq g' _ (pull_ord p.ord (back S)) (k _ S u kp)
  have kr : ok r.lt := e ▸ k _ S u kp
  obtain ⟨x, gd, sm, _⟩ := h.eq a C q r kq kr g' b
  have o : OrdPair p.lt r.lt (C2 S) := e ▸ pull_ord2 u
  refine ⟨r, kr, b, x, oeq_of u o (.cons ?_ (pr_list.2 ((s p r ⟨kp, g⟩ ⟨kr, gd (named_of g' c)⟩ rfl x (h.eq a C p p kp kp g rfl).2.2.1 sm o).map fun _ _ => wire_pr r.ord o)))⟩
  rw [List.append_nil, List.append_nil, c]
  refine pr_list.2 ⟨by simpa using n, fun k _ _ v w => ?_⟩
  obtain ⟨_, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? v); obtain ⟨_, m', rfl⟩ := List.mem_map.1 (List.mem_of_getElem? w)
  rw [i _ m, i' _ m']; exact .nil
variable {A : List Ev → Ev → Prop} {f : List Ev → Ev → Bool}
def TwinEq (p r : KP P Hs accts roles) : Prop := r.x = p.x ∧ (∀ mde, fair mde r.w = fair mde p.w) ∧
  (∀ k y, r.w.plan? k = some y → ∃ x, p.w.plan? k = some x ∧ x.p = y.p ∧ x.closed = y.closed ∧ (x.plan : Plan Term) = y.plan ∧ (x.outs : List (Option (Note Term))) = y.outs) ∧
  ∀ (j : Nat) e, p.x[j]? = some e → ordEv e = true → ow (ent r j) = ow (ent p j)
theorem twin_H (hP : P.Ok) (hv : P.vt = .empty) (hl : PLaw P Hs Ok) (bl : TwoOrders.OrderedCore.BLo P Hs Ok)
    (V : ∀ lt, StrictTotal lt → Ok (symOps lt) → VerdAt (designH P Hs Term (symOps lt)) (symEnv accts roles lt) A f) (p : KP P Hs accts roles) (kp : Ok (symOps p.lt))
    (n : InA A p.w.ev) (fr : fair .any p.w = true) : (∀ r : KP P Hs accts roles, Ok (symOps r.lt) → r.act = p.act → TwinEq p r) ∧ ((∀ k, ∀ x ∈ (inp p k).words, Der (OW p k) x) →
      ∀ lt, StrictTotal lt → Ok (symOps lt) → ∃ r : KP P Hs accts roles, r.lt = lt ∧ r.act = p.act ∧ r.ms.map Move.input = p.ms.map Move.input) := by
  obtain ⟨P, rfl⟩ : ∃ Q, P = emp Q := ⟨P, by cases P; cases hv; rfl⟩
  have T := fun lt (t : StrictTotal lt) (k : Ok (symOps lt)) => twins (l := lt) (TwoOrders.OrderedCore.alt_eq (symOps p.lt) lt P Hs) HEq.rfl
    (TwoOrders.OrderedCore.blind2_K ⟨numInj_sym _, bl, kp, k⟩ hP hl p.ord t) rfl (core_wire _ _ _ _ _ hl.doc) (TwoOrders.OrderedCore.fineCell_K hP hl p.ord) (TwoOrders.OrderedCore.fineCell_K hP hl t) (V _ p.ord kp) (V _ t k) p.ok n fr
  refine ⟨fun r kr a => ?_, fun k lt t kl => ?_⟩
  · have L := (T r.lt r.ord kr).1 r.ms r.w r.ok (by have := congrArg (reverse ·.1) a; simpa [Play.act, Play.x] using this) (congrArg Prod.snd a)
    refine ⟨congrArg reverse L.ev, L.fair, fun k y e => let ⟨x, a, b, c, d, g⟩ := L.plan k y e; ⟨x, a, b, c, eq_of_heq d, eq_of_heq g⟩, fun j e u => ?_⟩
    obtain ⟨d, d', a, b, z⟩ := L.view.get.2 j e u
    simp only [ent, getD_eq_getElem?_getD]; erw [a, b]; exact z.2
  · obtain ⟨ms, w, r, a, b, e⟩ := (T lt t kl).2 fun m ms0 u ms' u' s ru ⟨_, s1⟩ ⟨_, s2⟩ r' v x mx => by
      have kn := knows_sym (accts := accts) (roles := roles) (lt := lt)
      have cl := run_clean (kn.duty hl.pub (virtPub_empty rfl) hP (hl.sound _ (Safe.ord_of t) (numInj_sym _))) r' fun _ _ => trivial
      obtain ⟨z, s⟩ := s; have s := congrArg reverse s; rw [reverse_reverse, reverse_append, reverse_cons, append_assoc] at s
      refine known_of_der (fun a ⟨j, lt, e, h1, h2, h3, _⟩ => ?_) (k ms0.length x (by simpa [inp, ← s] using mx))
      have ln := ev_len ms0 ru
      rw [Play.x, ← s1, reverse_append, getElem?_append_left (by simp; omega)] at h1
      obtain ⟨d, d', a1, a2, _, a3⟩ := v.get.2 j e h1
      rw [ent, ← s2, reverse_append, getD_eq_getElem?_getD, getElem?_append_left (by simp; omega), a1, Option.getD_some, ← a3 h2] at h3
      have := view_K ms'.reverse (by rw [reverse_reverse]; exact r') d' (mem_reverse.1 (mem_of_getElem? a2)) (ow_sub h3)
      exact kn.mem _ a this (cl.K a this)
    exact ⟨⟨lt, t, ms, w, r⟩, rfl, Prod.ext (congrArg (fun e => e.reverse.map Ev.req) e) a, b⟩
end LedgerRules.Criterion.PlanWorlds
