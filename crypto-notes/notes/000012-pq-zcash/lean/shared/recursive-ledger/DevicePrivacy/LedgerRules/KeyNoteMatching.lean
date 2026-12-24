import DevicePrivacy.LedgerRules.PrivacyTwoPlays
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Keys and opened notes of two plain plays match. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles} {π S}
theorem acct_some {x a} (h : acct p x = some a) : a ∈ accts ∧ Val p (.pk a) x :=
  ⟨List.mem_of_find?_eq_some h, beq_iff_eq.1 (List.find?_some h :) ▸ .pk a⟩
theorem acct_of {x a} (m : a ∈ accts) (h : Val p (.pk a) x) : (acct p x).isNone = false := by
  cases h; rw [Option.isNone_eq_false_iff]; exact List.find?_isSome.2 ⟨a, m, beq_self_eq_true _⟩
def KeyM (p q : KP P two R accts roles) (π : Nat → Nat → Prop) (x y : Term) : Prop :=
  (∃ a b, acct p x = some a ∧ acct q y = some b ∧ π (keyN a) (keyN b)) ∨
  acct p x = none ∧ acct q y = none ∧ ∃ j : Nat, p.w.hkeys[j]? = some x ∧ q.w.hkeys[j]? = some y
theorem keyM_none {i i' x y} (h : KeyIs p none i x) (h' : KeyIs q none i' y) (e : i.getD 0 = i'.getD 0) : KeyM p q π x y := by
  obtain ⟨a, j, rfl, b⟩ := h; obtain ⟨a', j', rfl, b'⟩ := h'
  cases Nat.succ.inj e; exact .inr ⟨a, a', j, b, b'⟩
theorem Has.outE (F : Forms p) {r d} (h : Has p r d) (i) : shOut p.x r i = ((d.outs[i]?).map fun y =>
    .list [shKey y.1, .n (d.hk[i]?.getD 0 : Nat), .n y.2.1, .n (d.ord.idxOf (d.ins.length + i))]).getD .nil := by
  simp only [shOut, h.planE F, h.hkE F, Option.bind_some]
theorem Has.noteE {r d} (h : Has p r d) {i n} (e : noteAt p.w (.out r i) = some n) : ∃ y, d.outs[i]? = some y := by
  cases u : d.outs[i]? with
  | none => exact nomatch e.symm.trans (h.none i (List.getElem?_eq_none_iff.1 u))
  | some y => exact ⟨y, rfl⟩
theorem cm_rcm {lt} {n : Note Term} {x} (e : Note.cm (symOps lt) { n with rcm := x } = n.cm (symOps lt)) : x = n.rcm := by
  injection e with _ e; injection e with e; injection e with _ e; injection e
variable (c : Cx p q π S)
include c
namespace Cx
theorem noteM {k r t n} (h : NoteAt p k r t n) : ∃ r' n', NoteAt q k r' t n' ∧ π (3 * r) (3 * r') ∧ n.v = n'.v ∧ KeyM p q π n.pk n'.pk ∧
    (k + 1 < p.ms.length → NR (C2 S) n n') := by
  obtain ⟨i, e, u, o⟩ := id h
  obtain ⟨e', a, m⟩ := c.ev e
  cases m with
  | quiet x => exact x.elim
  | @out _ _ r' i' w m =>
    obtain ⟨⟨_, _, s⟩, x⟩ := c.F.ent k _ e; obtain ⟨⟨_, _, s'⟩, x'⟩ := c.F'.ent k _ a
    obtain ⟨d, _, _, hs⟩ := c.F.has s; obtain ⟨d', _, _, hs'⟩ := c.F'.has s'
    obtain ⟨y, ey⟩ := hs.noteE u
    obtain ⟨n0, o0, u0, v, ky⟩ := hs.outOf ey
    cases u.symm.trans u0
    cases c.T.inj (k + 1) (.pad r t) (.pad r _) _ (.inr ⟨k, Nat.lt_succ_self _, _, h⟩) (.inr ⟨k, Nat.lt_succ_self _, _, i, e, u, o0⟩) (.pad o) (.pad o0)
    rw [hs.outE c.F, hs'.outE c.F', ey] at m
    cases ey' : d'.outs[i']? with
    | none => rw [ey'] at m; cases m
    | some y' =>
      obtain ⟨n', o', u', v', ky'⟩ := hs'.outOf ey'
      simp only [ey', Option.map_some, Option.getD_some, Doc.list, dm_cons, dm_n, Int.natCast_inj] at m
      refine ⟨r', n', ⟨i', a, u', m.2.2.2.1 ▸ o'⟩, w, by rw [v, v', m.2.2.1], ?_, fun l => ?_⟩
      · have := m.1
        cases z : y.1 <;> cases z' : y'.1 <;> rw [z] at ky this <;> rw [z'] at ky' this
        · exact keyM_none ky ky' m.2.1
        · cases this
        · cases this
        · exact .inl ⟨_, _, ky.1, ky'.1, dm_w.1 this⟩
      · have z := c.pub.ent k l
        rw [x, x', u, u'] at z
        exact pr_note.1 ((flat_note n).wire (lt := p.lt) ▸ (flat_note n').wire (lt := q.lt) ▸ z)
theorem pkM {h a x} (s : Shown p h (.pk a)) (v : Val p (.pk a) x) : ∃ b y, b ∈ accts ∧ π (keyN a) (keyN b) ∧ Shown q h (.pk b) ∧
    Val q (.pk b) y ∧ (h < p.ms.length → C2 S x y) := by
  obtain ⟨k, l, e | ⟨r, t, n, u, w⟩⟩ := s
  · obtain ⟨e', z, m⟩ := c.ev e
    cases m with
    | quiet x => exact x.elim
    | pk m =>
      obtain ⟨_, v1, x1, _⟩ := c.F.ent k _ e; obtain ⟨y, v2, x2, mb⟩ := c.F'.ent k _ z
      refine ⟨_, y, mb, m, ⟨k, l, .inl z⟩, v2, fun g => ?_⟩
      have := c.pub.ent k (by omega)
      rw [x1, x2] at this; exact v.fn v1 ▸ pr_w.1 this
  · obtain ⟨r', n', u', _, _, ⟨_, b, w1, w2, m⟩ | ⟨w1, _⟩, z⟩ := c.noteM u
    · cases w.symm.trans w1
      exact ⟨b, _, (acct_some w2).1, m, ⟨k, l, .inr ⟨_, _, _, u', w2⟩⟩, (acct_some w2).2, fun g => v.fn (acct_some w).2 ▸ (z (by omega)).2.1⟩
    · cases w.symm.trans w1
theorem old_der {a} (o : Old p a) : Der (Vals p (p.ms.length - 1)) a :=
  let ⟨k, h⟩ := o; c.T.know _ k a (h.imp (fun x => ⟨by omega, x.2⟩) fun x => ⟨by omega, x.2⟩)
theorem der {a b} (r : C2 S a b) : Der (Vals p (p.ms.length - 1)) a := r.left.mono fun _ ⟨_, s⟩ => c.old_der (c.old _ _ s).1
theorem acct_half (n : 0 < p.ms.length) {a b} (r : C2 S a b) (h : (acct p a).isNone = false) : (acct q b).isNone = false := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Option.isNone_eq_false_iff.1 h)
  obtain ⟨m, v⟩ := acct_some e
  obtain ⟨y, _, m', _, _, v', z⟩ := c.pkM (c.T.seen _ _ _ v (c.der r) (.inr ⟨x, m, rfl⟩)) v
  exact acct_of m' ((c.u _ _ _ _ r (z (by omega))).1 rfl ▸ v')
theorem hk (n : 0 < p.ms.length) {x y} (h : KeyM p q π x y) (z : acct p x = none) : acct q y = none ∧ C2 S x y := by
  obtain ⟨_, _, w, _⟩ | ⟨_, w, j, u, v⟩ := h
  · cases z.symm.trans w
  refine ⟨w, c.pub.hkeys (fun k a b m => ?_) j x y u v⟩
  have r := (pr_iff.1 (c.pub.inp k)).2 _ m
  have := c.acct_half n r; have := c.symm.acct_half (c.pub.len ▸ n) r.flip
  cases e : (acct p a).isNone <;> cases e' : (acct q b).isNone <;> simp_all
/-- a shown word of an earlier entry has a partner -/
theorem partner {h ν a} (l : h < p.ms.length) (s : Shown p h ν) (v : Val p ν a) : ∃ b, C2 S a b :=
  let ⟨k, g, m⟩ := c.F.vis h ν a s v; let ⟨b, _, r⟩ := (c.pub.ent k (by omega)).left a (mem_wire.2 m); ⟨b, r⟩
/-- the seal ties the partner of rcm -/
theorem tie {n n' : Note Term} {x} (v : n.v = n'.v) (a : C2 S n.pk n'.pk) (b : C2 S n.psi n'.psi) (r : C2 S n.rcm x)
    (m : C2 S (n.cm (symOps p.lt)) (n'.cm (symOps q.lt))) : C2 S n.rcm n'.rcm :=
  cm_rcm ((c.u _ _ _ _ (NR.cm (lt := p.lt) (lt' := q.lt) (b := { n' with rcm := x }) ⟨v, a, b, r⟩).c2 m).1 rfl) ▸ r
omit c in
theorem _root_.DevicePrivacy.LedgerRules.Criterion.Has.pair {r d t n m f e} (h : Has p r d) (o : OutAt p r t n) : (bodyOf p d m f e).pairs[t]? = some (n.cm (symOps p.lt), n.psi) := by
  obtain ⟨_, _, a, j, s, u, sp, rfl⟩ := o
  cases (s.eq h.shut).2
  exact (get_map _ u).trans (by simp [pairOf, sp])
theorem openM {h r t n} (s : Shown p h (.rcm r t)) (o : OutAt p r t n) : ∃ r' n', π (3 * r) (3 * r') ∧ OutAt q r' t n' ∧ Shown q h (.rcm r' t) ∧
    n.v = n'.v ∧ KeyM p q π n.pk n'.pk ∧ (∀ a, acct p n.pk = some a → Shown p h (.pk a)) ∧ (h < p.ms.length → C2 S n.rcm n'.rcm) := by
  rcases id s with ⟨f, e, _, ⟨k, j, v, k1, an, l, u, x⟩, o1, z⟩ | ⟨k, l, _, u⟩
  · cases o1.eq o
    obtain ⟨d, _, _, _, _, _, _, r', d', _, _, _, a, a', w, sm, _, _, g⟩ := c.verM u x
    obtain ⟨i, y, e1, e2, _, e3, ky⟩ := a.has.outAt o
    have y0 : y.1 = none := ky.1.symm.trans z
    obtain ⟨i', y', e2', y0', e4, e5, e6⟩ := sm.hos i y e2 y0
    obtain ⟨n', o', _, e3', ky'⟩ := a'.has.outOf e2'
    rw [← e6, a.has.idx e1] at o'
    rw [y0] at ky; rw [y0'] at ky'
    have km : KeyM p q π _ _ := keyM_none ky ky' e4
    have ev : n.v = n'.v := by rw [e3, e3', e5]
    refine ⟨r', n', w, o', .inl ⟨_, _, _, a'.out l, o', ky'.1⟩, ev, km, fun b w => (nomatch z.symm.trans w), fun lt => ?_⟩
    obtain ⟨_, pr⟩ := c.partner lt s (.rcm o)
    have := (g (by omega)).1.pairs.2 t _ _ (a.has.pair o) (a'.has.pair o')
    exact c.tie ev (c.hk (by omega) km z).2 this.2 pr this.1
  · obtain ⟨r', n', u', w, ev, km, g⟩ := c.noteM u
    cases u.choose_spec.2.2.eq o
    exact ⟨r', n', w, u'.choose_spec.2.2, .inr ⟨k, l, _, u'⟩, ev, km, fun a z => ⟨k, l, .inr ⟨_, _, _, u, z⟩⟩, fun lt => (g (by omega)).2.2.2⟩
omit c in
theorem _root_.DevicePrivacy.LedgerRules.Criterion.Has.chgIs {r d n} (h : Has p r d) (o : ChgOf p r n) : n.v = .ofNat d.cap ∧ KeyIs p d.chg d.hk[d.outs.length]? n.pk ∧
    d.pl.q.hd.As[P.cells d.ord.length - 1]? = some n.psi := by
  obtain ⟨_, e, v, k, a⟩ := h.chg
  cases o.eq ⟨_, _, h.shut, e⟩
  exact ⟨v, k, by rw [← h.As, ← List.getLast?_eq_getElem?]; exact a⟩
theorem chgM {h r n} (s : Shown p h (.rcmF r)) (o : ChgOf p r n) : ∃ r' n' j, π (3 * r) (3 * r') ∧ ChgOf q r' n' ∧ Shown q h (.rcmF r') ∧
    n.v = n'.v ∧ C2 S n.pk n'.pk ∧ Val p (.A r j) n.psi ∧ Val q (.A r' j) n'.psi ∧ (h < p.ms.length → C2 S n.rcm n'.rcm) := by
  obtain ⟨f, e, _, ⟨k, j, v, k1, an, l, u, x⟩, o1, z⟩ := id s
  cases o1.eq o
  obtain ⟨d, _, _, _, _, _, _, r', d', n', _, _, a, a', w, sm, _, _, g⟩ := c.verM u x
  cases a.chg.eq o
  obtain ⟨v1, ky, ps⟩ := a.has.chgIs o; obtain ⟨v1', ky', ps'⟩ := a'.has.chgIs a'.chg
  have y0 : d.chg = none := ky.1.symm.trans z
  obtain ⟨y0', e4, e5⟩ := sm.chg y0
  rw [y0] at ky; rw [y0'] at ky'; rw [← sm.num.1] at ps'
  have ev : n.v = n'.v := by rw [v1, v1', e5]
  have pk := (c.hk (Nat.zero_lt_of_lt (c.at_lt u)) (keyM_none ky ky' e4) z).2
  refine ⟨r', n', _, w, a'.chg, ⟨_, _, _, a'.out l, a'.chg, ky'.1⟩, ev, pk, .A a.has.shut ps, .A a'.has.shut ps', fun lt => ?_⟩
  obtain ⟨_, pr⟩ := c.partner lt s (.rcmF o)
  have g := (g (by omega)).1
  exact c.tie (n := atFee n f) (n' := atFee n' f) (by simp only [atFee, ev]) pk (g.hd.As.2 _ _ _ ps ps') pr g.cmF
end Cx
end DevicePrivacy.LedgerRules.Criterion
