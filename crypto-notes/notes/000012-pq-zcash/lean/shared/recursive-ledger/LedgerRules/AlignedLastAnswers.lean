import LedgerRules.AlignedPackSets
/-! The matching and the last answers. -/
namespace LedgerRules.Criterion.UnseenPacks
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles} {π S}
section
variable (c : Cx p q π S)
include c
namespace Cx
theorem slotM {h r t b a f e z pl} (x : PV p h (.g r t b) a) (o : Out p h r f e) (sh : Shut p r z pl) (lt : t < (wired pl).length) :
    ∃ s' w, PM π (.g r t b) s' ∧ PV q (p.ms.length + 1) s' w ∧ (h < p.ms.length → C2 S a w) := by
  obtain ⟨k, j, v, k1, an, l, u, y⟩ := o
  obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, _, _, s, s', w, sm, _, _, g⟩ := c.verM u y
  cases (sh.eq s.has.shut).2
  obtain ⟨g1, g2, e1, e2⟩ := some_of (s.lens s' sm).2.2 (i := t) (by simpa [bodyOf] using lt)
  cases b
  · exact ⟨_, _, .g w, (s'.slot (c.hq s') e2).1, fun lt => x.fn c.F (s.slot l e1).1 ▸ ((g (by omega)).pairs.2 _ _ _ e1 e2).1⟩
  · exact ⟨_, _, .g w, (s'.slot (c.hq s') e2).2, fun lt => x.fn c.F (s.slot l e1).2 ▸ ((g (by omega)).pairs.2 _ _ _ e1 e2).2⟩
theorem tot {h s a} (lh : h < p.ms.length) (x : PV p h s a) : ∃ s' b, PM π s s' ∧ PV q (p.ms.length + 1) s' b ∧ (h < p.ms.length → C2 S a b) := by
  obtain ⟨ν, nm, sh, vl⟩ := id x
  have lt : ∀ {α} {l : List α} {i : Nat} {y}, l[i]? = some y → i < l.length := fun e => (List.getElem?_eq_some_iff.1 e).1
  cases nm with
  | cm => obtain ⟨_, _, o⟩ := sh; cases vl with | cm z => obtain ⟨_, _, _, _, z, e, _⟩ := z; exact c.slotM x o z (lt e)
  | nf => obtain ⟨_, _, o, _⟩ := sh; cases vl with | nf _ z e => exact c.slotM x o z (lt e)
  | pad =>
    cases vl with | pad z =>
    rcases sh with ⟨_, _, o⟩ | ⟨k, l, _, u⟩
    · obtain ⟨_, _, _, _, z, e, _⟩ := z; exact c.slotM x o z (lt e)
    · obtain ⟨r', n', u', w, _, _, g⟩ := c.noteM u
      cases u.choose_spec.2.2.eq z
      exact ⟨_, _, .g w, ⟨_, .pad, .inr ⟨k, by omega, _, u'⟩, .pad u'.choose_spec.2.2⟩, fun _ => (g (by omega)).2.2.1⟩
  | rcm => cases vl with | rcm z => obtain ⟨_, _, w, o, s', _, _, _, g⟩ := c.openM sh z; exact ⟨_, _, .rcm w, ⟨_, .rcm, s', .rcm o⟩, g⟩
  | rcmF => cases vl with | rcmF z => obtain ⟨_, _, _, w, o, s', _, _, _, _, g⟩ := c.chgM sh z; exact ⟨_, _, .rcmF w, ⟨_, .rcmF, s', .rcmF o⟩, g⟩
  | pk => obtain ⟨_, _, _, w, s', v, g⟩ := c.pkM sh vl; exact ⟨_, _, .pk w, ⟨_, .pk, s'.up (by omega), v⟩, g⟩
  | A =>
    obtain ⟨_, _, k, j, v, k1, an, l, u, y⟩ := sh
    obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, _, _, s, s', w, sm, _, _, g⟩ := c.verM u y
    cases vl with | A z e =>
    cases (z.eq s.has.shut).2
    obtain ⟨_, b, _, e2⟩ := some_of (s.lens s' sm).1 (lt e)
    exact ⟨_, b, .A w, s'.A (c.hq s') e2, fun _ => (g (by omega)).hd.As.2 _ _ _ e e2⟩
  | memo =>
    obtain ⟨⟨_, _, k, j, v, k1, an, l, u, y⟩, _, _, z, i⟩ := sh
    obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, _, _, s, s', w, sm, _, _, g⟩ := c.verM u y
    cases (z.eq s.has.shut).2
    obtain ⟨_, b, e, e2⟩ := some_of (s.lens s' sm).2.1 i
    exact ⟨_, b, .memo w, s'.memo (c.hq s') e2, fun _ => x.fn c.F (s.memo l e) ▸ (g (by omega)).hd.memo.2 _ _ _ e e2⟩
  | cmF =>
    obtain ⟨_, k, j, v, k1, an, l, u, y⟩ := sh
    obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, _, _, s, s', w, sm, _, _, g⟩ := c.verM u y
    exact ⟨_, _, .cmF w, s'.cmF (c.hq s'), fun _ => x.fn c.F (s.cmF l) ▸ (g (by omega)).cmF⟩
  | relV y0 =>
    obtain ⟨_, e, ⟨k, l, j, v, _, _, _, _, u, y⟩ | ⟨_, _, _, y⟩ | ⟨⟨_, _, _, _, _, y⟩, _⟩⟩ := sh <;> cases Nat.succ.inj e <;> obtain ⟨_, _, y1⟩ := y0
    · obtain ⟨_, _, y2⟩ := id y; cases y2.symm.trans y1
      obtain ⟨y0, _, _, _, _, z, _, _, _, _, e, _⟩ := c.F.ver _ _ _ _ _ _ y
      obtain ⟨w, t, u, pt, rt⟩ : ∃ w t, PackAt p k j w ∧ p.w.pack? w = some t ∧ t.rel = _ + 1 := by
        rcases u with u | ⟨_, rfl | ⟨_, _, _, u, a, b, d⟩⟩
        · exact ⟨_, _, u, z, e⟩
        · omega
        · cases z.symm.trans b; exact ⟨_, _, u, a, d.trans e⟩
      obtain ⟨_, t', _, _, r, g⟩ := c.relS u pt
      rw [rt] at r g; generalize t'.rel = o at r g
      cases r with
      | ver _ x s' x' w =>
        obtain ⟨_, _, x⟩ := x; cases x.symm.trans y1
        exact ⟨_, _, .relV w, c.symm.relV s' x' (by rw [c.pub.len]), fun _ => by cases vl; exact pr_w.1 (g (by omega))⟩
      | off x => cases x.symm.trans y1
      | agg x => obtain ⟨_, x⟩ := x; cases x.symm.trans y1
    · cases y.symm.trans y1
    · cases y.symm.trans y1
  | relO y0 =>
    obtain ⟨_, e, ⟨_, _, _, _, _, _, _, _, _, _, _, y⟩ | ⟨l, _⟩ | ⟨⟨_, _, _, _, _, y⟩, _⟩⟩ := sh <;> cases Nat.succ.inj e
    · cases y.symm.trans y0
    rotate_left; · cases y.symm.trans y0
    obtain ⟨_, z, m⟩ := c.ev y0
    cases m with
    | quiet x => exact x.elim
    | offer =>
      refine ⟨_, _, .relO, ⟨_, .relO z, ⟨_, rfl, .inr (.inl ⟨by omega, _, _, z⟩)⟩, .rel _⟩, fun _ => ?_⟩
      obtain ⟨_, _, _, _, _, x1⟩ := c.F.ent _ _ y0; obtain ⟨_, _, _, _, _, x2⟩ := c.F'.ent _ _ z
      have := c.pub.ent _ (Nat.lt_of_le_of_lt l ‹_›)
      rw [x1, x2] at this; cases vl; exact pr_w.1 (pr_cons.1 this).1
  | relA y0 =>
    obtain ⟨_, y1⟩ := id y0
    obtain ⟨_, e, ⟨_, _, _, _, _, _, _, _, _, _, _, y⟩ | ⟨_, _, _, y⟩ | ⟨_, k, l, j, v, y, u, py, ry⟩⟩ := sh <;> cases Nat.succ.inj e
    · cases y.symm.trans y1
    · cases y.symm.trans y1
    obtain ⟨v', y', u', py', r, g⟩ := c.relS u py
    rw [ry] at r g; generalize ry' : y'.rel = t at r g
    cases r with
    | ver _ s => obtain ⟨_, _, x⟩ := s; cases x.symm.trans y1
    | off x => cases x.symm.trans y1
    | agg _ x => exact ⟨_, _, .relO, ⟨_, .relA x, ⟨_, rfl, .inr (.inr ⟨⟨_, _, _, _, x⟩, k, by omega, j, v', y', u', py', ry'⟩)⟩, .rel _⟩,
        fun _ => by cases vl; exact pr_w.1 (g (by omega))⟩
/-- what was seen lies inside the matching -/
theorem sup {a b} (x : C2 S a b) : C2 (M p q π (p.ms.length + 1)) a b := x.mono fun a b s => by
  have n : 0 < p.ms.length := by obtain ⟨k, h | h⟩ := (c.old a b s).1 <;> omega
  obtain ⟨b', r⟩ := Cl.lift (S := fun a b => M p q π (p.ms.length + 1) a b ∧ C2 S a b) (fun x v => let ⟨s, v⟩ := Vals.pv v; let ⟨s', y, u, w, g⟩ := c.tot (by omega) v
    ⟨y, .base ⟨⟨s, s', u, let ⟨ν, a, b, d⟩ := v; ⟨ν, a, b.up (by omega), d⟩, w⟩, g (by omega)⟩⟩) (c.old_der (c.old a b s).1)
  cases (c.u _ _ _ _ (.base s) (r.mono fun _ _ m => m.2)).1 rfl
  exact r.mono fun _ _ m => .base m.1
theorem nr (n0 : 0 < p.ms.length) {r t n} (s : Shown p (p.ms.length + 1) (.rcm r t)) (o : OutAt p r t n) : ∃ r' n', π (3 * r) (3 * r') ∧ OutAt q r' t n' ∧
    NR (C2 (M p q π (p.ms.length + 1))) n n' ∧ (acct p n.pk = none → acct q n'.pk = none) := by
  obtain ⟨r', n', w, o', s', v, km, sh, _⟩ := c.openM s o
  have pad : ∀ {p : KP P two R accts roles} {h r}, Shown p h (.rcm r t) → Shown p h (.pad r t) := fun s => s.imp_left fun ⟨f, e, _, x, _⟩ => ⟨f, e, x⟩
  refine ⟨r', n', w, o', ⟨v, ?_, .base ⟨_, _, .g w, ⟨_, .pad, pad s, .pad o⟩, _, .pad, pad s', .pad o'⟩,
    .base ⟨_, _, .rcm w, ⟨_, .rcm, s, .rcm o⟩, _, .rcm, s', .rcm o'⟩⟩, fun z => (c.hk n0 km z).1⟩
  obtain ⟨a, b, u, u', m⟩ | ⟨u, _⟩ := id km
  · obtain ⟨_, _, _, m', s2, v2, _⟩ := c.pkM (sh a u) (acct_some u).2
    cases keyN_inj ((c.bij _ _ _ _ m m').1 rfl)
    exact .base ⟨_, _, .pk m, ⟨_, .pk, sh a u, (acct_some u).2⟩, _, .pk, s2, (acct_some u').2⟩
  · exact c.sup (c.hk n0 km u).2
theorem nrF {r n} (s : Shown p (p.ms.length + 1) (.rcmF r)) (o : ChgOf p r n) : ∃ r' n', π (3 * r) (3 * r') ∧ ChgOf q r' n' ∧
    Shown q (p.ms.length + 1) (.rcmF r') ∧ ∀ f, NR (C2 (M p q π (p.ms.length + 1))) (atFee n f) (atFee n' f) := by
  obtain ⟨r', n', j, w, o', s', v, k, a, a', _⟩ := c.chgM s o
  have sa : ∀ {p : KP P two R accts roles} {h r}, Shown p h (.rcmF r) → Shown p h (.A r j) := fun ⟨f, e, _, x, _⟩ => ⟨f, e, x⟩
  exact ⟨r', n', w, o', s', fun f => ⟨by simp only [atFee, v], c.sup k, .base ⟨_, _, .A w, ⟨_, .A, sa s, a⟩, _, .A, sa s', a'⟩,
    .base ⟨_, _, .rcmF w, ⟨_, .rcmF, s, (Val.rcmF o :)⟩, _, .rcmF, s', (Val.rcmF o' :)⟩⟩⟩
theorem half {a b} (x : M p q π (p.ms.length + 1) a b) : Built (M p q π (p.ms.length + 1)) a b ∨ Opaque (Vals p (p.ms.length + 1)) a := by
  obtain ⟨s, s', u, ⟨ν, nm, sh, vl⟩, y⟩ := x
  refine Classical.or_iff_not_imp_left.2 fun nb => c.T.opq _ ν a vl ?_ ?_
  · rintro r t rfl op
    cases nm; cases u with | g w0 =>
    cases vl with | cm o =>
    obtain ⟨_, _, w, o', g, _⟩ := c.nr (let ⟨_, _, z⟩ := sh; c.pos z) op o
    cases plan_fn c.bij w w0
    obtain ⟨_, nm', _, vl'⟩ := y
    cases nm' with
    | cm => cases vl'.fn (.cm o'); exact nb g.cm
    | nf => exact kind_clash vl' o'
  · rintro r f rfl op
    cases nm; cases u with | cmF w0 =>
    cases vl with | cmF _ o =>
    obtain ⟨_, _, w, o', _, g⟩ := c.nrF op o
    obtain ⟨_, k, j, v, k1, an, l, z, x⟩ := sh
    obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, _, _, s1, s2, w', _⟩ := c.verM z x
    cases plan_fn c.bij w w0; cases plan_fn c.bij w w'; cases o'.eq s2.chg
    cases y.fn c.F' (s2.cmF (c.hq s2)); exact nb (g f).cm
theorem rep {h a b a' b'} (x : M p q π h a b) (y : M p q π h a' b') (e : a = a') : b = b' := by
  obtain ⟨_, _, u, v, w⟩ := x; obtain ⟨_, _, u', v', w'⟩ := y
  cases v.inj c.F c.T (e ▸ v'); cases u.fn c.bij u'; exact w.fn c.F' w'
theorem biU : BiU (M p q π (p.ms.length + 1)) := by
  refine biU_of_pres (fun a b => M p q π (p.ms.length + 1) a b ∧ Opaque (Vals p (p.ms.length + 1)) a ∧ Opaque (Vals q (p.ms.length + 1)) b) (fun a b x => ?_)
    (fun a b x => ⟨x.2.1.anti fun _ ⟨_, _, _, _, v, _⟩ => v.vals, x.2.2.anti fun _ ⟨_, _, _, _, _, v⟩ => v.vals⟩)
    fun _ _ _ _ x y => ⟨c.rep x.1 y.1, c.symm.rep x.1.flip y.1.flip⟩
  rcases c.half x with h | h; exact .inl h
  have := c.symm.half (c.pub.len ▸ x.flip); rw [← c.pub.len] at this
  exact this.imp (fun g => g.flip.mono fun _ _ m => .base (M.flip m)) fun g => ⟨x, h, g⟩
end Cx
end
abbrev Q (p q : KP P two R accts roles) (π) := C2 (M p q π (p.ms.length + 1))
variable (c : Cx p q π S)
include c
namespace Cx
theorem qflip {a b} (h : Q p q π a b) : Q q p (flip π) b a := by
  unfold Q; rw [← c.pub.len]; exact h.flip.mono fun _ _ m => .base (M.flip m)
theorem packS {k j v y} (h : PackAt p k j v) (u : p.w.pack? v = some y) : ∃ v' y', PackAt q k j v' ∧ q.w.pack? v' = some y' ∧
    LP (ER (Q p q π)) y.pack y'.pack ∧ DP (Q p q π) (relW (env p) y.rel) (relW (env q) y'.rel) ∧ okd p y = okd q y' := by
  have l := c.at_lt h
  obtain ⟨v', y', h', u', r, -⟩ := c.relS h u
  refine ⟨v', y', h', u', and_left_comm.1 ⟨?_, ?_⟩⟩
  · generalize e : y.rel = t at r; generalize e' : y'.rel = t' at r
    cases r with
    | ver s x s' x' w => exact .w (.base ⟨_, _, .relV w, c.relV s x rfl, c.symm.relV s' x' (by rw [c.pub.len])⟩)
    | off x z => exact have := c.lt x; .w (.base ⟨_, _, .relO, ⟨_, .relO x, ⟨_, rfl, .inr (.inl ⟨by omega, _, _, x⟩)⟩, .rel _⟩, _, .relO z, ⟨_, rfl, .inr (.inl ⟨by omega, _, _, z⟩)⟩, .rel _⟩)
    | agg x z => exact .w (.base ⟨_, _, .relO, ⟨_, .relA x, ⟨_, rfl, .inr (.inr ⟨⟨_, _, _, _, x⟩, k, by omega, _, _, _, h, u, e⟩)⟩, .rel _⟩,
        _, .relA z, ⟨_, rfl, .inr (.inr ⟨⟨_, _, _, _, z⟩, k, by omega, _, _, _, h', u', e'⟩)⟩, .rel _⟩)
  obtain ⟨k', lt, md⟩ := c.F.pack k j v y h u
  obtain ⟨v2, h2, m, -⟩ := c.packM h
  cases h'.eq h2
  by_cases x : ∃ r f an e, Ver p k' v r f an e
  · obtain ⟨_, _, _, _, x⟩ := x
    obtain ⟨d, n, _, _, _, _, _, _, _, _, _, s, s', w, sm, _, a⟩ := c.core (.inl h) x (.inl h') m (by omega)
    cases u.symm.trans s.pack; cases u'.symm.trans s'.pack
    refine ⟨⟨_, ?_, .refl _⟩, s.eq.2.2.1.trans s'.eq.2.2.1.symm⟩
    rw [s.eq.1, s'.eq.1]; exact lr_cons.2 ⟨s.er (c.hp s) s' sm w (c.hq s') (c.sup a), lr_nil⟩
  · obtain ⟨_, u2, g⟩ := c.pubR k' (by omega) v v' y md u m fun _ _ _ _ z => (x ⟨_, _, _, _, z⟩).elim
    cases u'.symm.trans u2
    refine ⟨g.pack.mono fun ⟨b, t, a⟩ ⟨b', t', a'⟩ e => ?_, g.okd⟩
    obtain ⟨rfl, an⟩ := e.anc
    rcases e.src with z | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s, s', w, sm, _, rfl, rfl⟩, _⟩
    · exact pr_ent.1 (.cons (z.mono fun _ _ _ _ => c.sup) (.cons (.n _) (.cons (.w (c.sup an)) .nil)))
    · exact s.er (c.hp s) s' sm w (c.hq s') (c.sup an)
theorem idM {y y' r z pl} (g : ER (Q p q π) y y') (s : Shut p r z pl) (e : (hd p y.1).txid = pl.q.hd.m (symOps p.lt) P) :
    ∃ d n f x r' d' n', Has p r d ∧ ChgOf p r n ∧ Out p (p.ms.length + 1) r f x ∧ π (3 * r) (3 * r') ∧ Has q r' d' ∧ ChgOf q r' n' ∧ Out q (p.ms.length + 1) r' f x ∧
      d.ord.length = d'.ord.length ∧ (hd q y'.1).txid = d'.pl.q.hd.m (symOps q.lt) P := by
  obtain ⟨f, x, k, j, v, k1, an, l, u, t⟩ := c.T.tree (p.ms.length + 1) r z pl s (tree_eq e ▸
    (c2_tree (lt := p.lt) (lt' := q.lt) DomainTagNumber.ta g.hd.As).left.mono fun _ m => by obtain ⟨_, _, _, _, v, _⟩ := m; exact .base v.vals)
  obtain ⟨d, n, _, _, _, v', _, r', d', n', _, _, _, _, a, a', w, sm, _, b, _⟩ := c.verM u t
  cases (s.eq a.has.shut).2
  exact ⟨d, n, f, x, r', d', n', a.has, a.chg, a.out l, w, a'.has, a'.chg, a'.out (c.hq a'), sm.num.1,
    (c.biU _ _ _ _ g.hd.m (a.er l a' sm w (c.hq a') (t := 0) (c.sup b)).hd.m).1 e⟩
theorem hosM {r r' d d' f x} {t : Nat} {y y'} (h : Has p r d) (h' : Has q r' d') (w : π (3 * r) (3 * r')) (o : Out p (p.ms.length + 1) r f x)
    (e : (wired d.pl)[t]? = some y) (e' : (wired d'.pl)[t]? = some y') (b : (!y.1.sp && hostileKey (env p) p.w y.1.nt) = true) :
    (!y'.1.sp && hostileKey (env q) q.w y'.1.nt) = true ∧ NR (Q p q π) y.1.nt y'.1.nt := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at b ⊢
  have u : OutAt p r t y.1.nt := ⟨_, _, _, _, h.shut, e, b.1, rfl⟩
  have z := Option.isNone_iff_eq_none.1 ((c.F.hostile _ ⟨r, .inr ⟨t, u⟩⟩ 0).2 ▸ b.2)
  obtain ⟨_, n', w', u', g, k⟩ := c.nr (c.pos o) (.inl ⟨_, _, _, o, u, z⟩) u
  cases plan_fn c.bij w w'
  obtain ⟨_, _, _, _, s, e2, sp, rfl⟩ := id u'
  cases (s.eq h'.shut).2; cases e'.symm.trans e2
  exact ⟨⟨sp, (c.F'.hostile _ ⟨r', .inr ⟨t, u'⟩⟩ 0).2.trans (by rw [k z]; rfl)⟩, g⟩
theorem hosF {r r' n n' f x fe} (h : ChgOf p r n) (h' : ChgOf q r' n') (w : π (3 * r) (3 * r')) (o : Out p (p.ms.length + 1) r f x)
    (b : hostileKey (env p) p.w (atFee n fe) = true) : hostileKey (env q) q.w (atFee n' fe) = true ∧ NR (Q p q π) (atFee n fe) (atFee n' fe) := by
  obtain ⟨_, _, w', u', ⟨_, _, _, _, u2, k⟩, g⟩ := c.nrF ⟨_, _, _, o, h, Option.isNone_iff_eq_none.1 ((c.F.hostile _ ⟨r, .inl h⟩ fe).1 ▸ b)⟩ h
  cases plan_fn c.bij w w'; cases h'.eq u'; cases h'.eq u2
  exact ⟨(c.F'.hostile _ ⟨r', .inl h'⟩ fe).1.trans (by rw [k]; rfl), g fe⟩
theorem owedM {y y'} (g : ER (Q p q π) y y') : LR (NR (Q p q π)) ((madeBy p.w (hd p y.1)).filter (hostileKey (env p) p.w))
    ((madeBy q.w (hd q y'.1)).filter (hostileKey (env q) q.w)) := by
  by_cases x : ∃ r z pl, Shut p r z pl ∧ (hd p y.1).txid = pl.q.hd.m (symOps p.lt) P
  · obtain ⟨r, _, _, s, e⟩ := x
    obtain ⟨d, n, f, x, r', d', n', h, u, o, w, h', u', o', l, e'⟩ := c.idM g s e
    cases (s.eq h.shut).2
    obtain ⟨_, _, s1, m⟩ := id u; cases (s1.eq s).2; obtain ⟨_, _, s2, m'⟩ := id u'; cases (s2.eq h'.shut).2
    have fe : (hd q y'.1).fee = (hd p y.1).fee := congrArg UInt64.toNat g.num.2.1.symm
    rw [h.made _ n e m, h'.made _ n' e' m', fe]
    erw [List.filter_append, List.filter_append, filt, filt]
    rw [c.pub.len] at o'
    refine .app (LR.filterMap (Q := fun a b => ∃ t : Nat, (wired d.pl)[t]? = some a ∧ (wired d'.pl)[t]? = some b)
      ⟨by rw [h.perm.2.1, h'.perm.2.1, l], fun t _ _ a b => ⟨t, a, b⟩⟩ fun a b ⟨t, i, j⟩ => ?_) ?_
    · have s := c.hosM h h' w o i j; have s' := fun z => (c.symm.hosM h' h w o' j i z).1
      split
      · rw [ite_eq_left (s ‹_›).1]; exact lr_cons.2 ⟨(s ‹_›).2, lr_nil⟩
      · rw [ite_eq_right fun z => ‹¬ _› (s' z)]; exact lr_nil
    · have s := c.hosF (fe := (hd p y.1).fee) u u' w o; have s' := fun z => (c.symm.hosF (fe := (hd p y.1).fee) u' u w o' z).1
      erw [List.filter_cons, List.filter_cons]
      split
      · rw [ite_eq_left (s ‹_›).1]; exact lr_cons.2 ⟨(s ‹_›).2, lr_nil⟩
      · rw [ite_eq_right fun z => ‹¬ _› (s' z)]; exact lr_nil
  · rw [c.F.free _ fun r z pl s e => x ⟨r, z, pl, s, e⟩, c.F'.free _ fun r z pl s e => ?_]; exact lr_nil
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _, _, _, e'⟩ := c.symm.idM (pr_ent.1 ((pr_ent.2 g).flip.mono fun _ _ _ _ => c.qflip)) s e
    exact x ⟨_, _, _, h.shut, e'⟩
theorem owed {b b' : Blk Term} (g : LR (LP (ER (Q p q π))) b b') : DP (Q p q π) (owedD p b) (owedD q b') := by
  obtain ⟨m, this, pm⟩ := LP.flat g
  refine .set ?_ (((pm.map _).flatMap_right _).map _)
  exact dp_dl (((this.map (S := fun a b => ∃ y y', ER (Q p q π) y y' ∧ a = y.1 ∧ b = y'.1) fun y y' e => ⟨y, y', e, rfl, rfl⟩).flatMap
    fun _ _ ⟨_, _, e, u, v⟩ => u ▸ v ▸ c.owedM e).mono fun _ _ _ _ n => (pr_note.2 n).dp (flat_note _))
theorem owedP {a b b' d : Blk Term} (u : a.Perm b) (g : LR (LP (ER (Q p q π))) b b') (v : d.Perm b') : DP (Q p q π) (owedD p a) (owedD q d) := by
  obtain ⟨m, x, y⟩ := lr_permL u.symm g
  have := c.owed x; unfold owedD Doc.bag at this ⊢
  generalize hA : Doc.list _ = A at this; generalize hB : Doc.list (List.map dNote (LedgerRules.owed _ q.w _)) = B at this
  cases this with | set s t => exact .set s ((dlist_inj hB ▸ t :).trans ((((y.trans v.symm).flatten.map _).flatMap_right _).map _))
theorem up {d d'} (h : PR (C2 S) d d') (f : Flat d) : DP (Q p q π) d d' := (h.mono fun _ _ _ _ => c.sup).dp f
theorem outS {k : Nat} {r i n} (e : p.x[k]? = some (.reveal (.note (.out r i)))) (u : noteAt p.w (.out r i) = some n) :
    ∃ r' i' n', q.x[k]? = some (.reveal (.note (.out r' i'))) ∧ noteAt q.w (.out r' i') = some n' ∧ NR (Q p q π) n n' := by
  obtain ⟨⟨_, _, s⟩, _⟩ := c.F.ent k _ e; obtain ⟨d, _, _, hs⟩ := c.F.has s
  obtain ⟨y, ey⟩ := hs.noteE u; obtain ⟨_, o, u0, _⟩ := hs.outOf ey
  cases u.symm.trans u0
  obtain ⟨r', n', ⟨i', e', u', o'⟩, w, _⟩ := c.noteM ⟨i, e, u, o⟩
  obtain ⟨_, _, w', o2, g, _⟩ := c.nr (Nat.zero_lt_of_lt (c.lt e)) (.inr ⟨k, Nat.lt_succ_of_lt (c.lt e), n, i, e, u, o⟩) o
  cases plan_fn c.bij w w'; cases o'.eq o2
  exact ⟨r', i', n', e', u', g⟩
theorem last {k} (l : k + 1 = p.ms.length) : DP (Q p q π) (ent p k) (ent q k) := by
  have l1 : k + 1 = p.x.length := c.F.len.1 ▸ l
  have l2 : k + 1 = q.x.length := c.len ▸ l1
  obtain ⟨e, h⟩ : ∃ e, p.x[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨e', h', m⟩ := c.ev h
  have x := c.F.ent k e h; have x' := c.F'.ent k e' h'; have i := c.pub.inp k
  cases m with
  | quiet u u' =>
    obtain ⟨_, _, g, g'⟩ := some_of c.pub.len (i := k) (by omega)
    rcases quiet_ent c.F h g u with ⟨a, z, b⟩ | ⟨_, _, _, b, a⟩ <;> rcases quiet_ent c.F' h' g' u' with ⟨a', z', b'⟩ | ⟨_, _, _, b', a'⟩ <;>
      rw [a, a'] <;> rw [b, b'] at i
    · exact .nil
    · cases z <;> cases i; rename_i i _; cases i
    · cases z' <;> cases i; rename_i i _; cases i
    · exact c.up (pr_cons.1 (pr_cons.1 (pr_cons.1 (pr_cons.1 i).2).2).2).1 (flat_dl flat_fact _)
  | @send v _ v' _ s s' r =>
    have a : PackAt p k 0 v := .inl ⟨_, h, s, rfl⟩
    have a' : PackAt q k 0 v' := .inl ⟨_, h', s', rfl⟩
    simp only [EntIs, s, s', ite_true] at x x'
    cases u : p.w.pack? v with
    | some y =>
      obtain ⟨_, y', b, u', g1, g2, g3⟩ := c.packS a u
      cases a'.eq b
      simp only [u, u'] at x x'
      obtain ⟨_, o, x⟩ := x; obtain ⟨_, o', x'⟩ := x'
      rw [x, x', o l1, o' l2, g3]
      exact .cons (dp_roles r) (.cons (.n _) (.cons g2 (.cons g1.dp (.cons (c.owed (lr_cons.2 ⟨g1, lr_nil⟩)) .nil))))
    | none =>
      cases u' : q.w.pack? v' with
      | some y => obtain ⟨_, _, b, z, _⟩ := c.symm.packS a' u'; cases a.eq b; cases u.symm.trans z
      | none => simp only [u, u'] at x x'; rw [x, x']; exact .cons (dp_roles r) (.n _)
  | mine m =>
    cases (plain_ev c.g (List.mem_of_getElem? h) :); cases (plain_ev c.g' (List.mem_of_getElem? h') :)
    obtain ⟨ks, _, w, o, x⟩ := x; obtain ⟨ks', _, w', o', x'⟩ := x'
    have w := mapM_at w; have w' := mapM_at w'
    have g : LR (fun y y' => LP (ER (Q p q π)) y.pack y'.pack ∧ DP (Q p q π) (relW (env p) y.rel) (relW (env q) y'.rel)) ks ks' := by
      refine ⟨by rw [← w.1, ← w'.1, (dm_map m).1], fun j y y' a a' => ?_⟩
      obtain ⟨v, v', b, b'⟩ := some_of (dm_map m).1 (i := j) (w.1 ▸ (List.getElem?_eq_some_iff.1 a).1)
      obtain ⟨_, _, t, u', g1, g2, _⟩ := c.packS (.inr ⟨_, _, _, _, _, h, b⟩) (w.2 j v y b a)
      cases t.eq (.inr ⟨_, _, _, _, _, h', b'⟩); cases u'.symm.trans (w'.2 j _ y' b' a')
      exact ⟨g1, g2⟩
    have g1 := g.map (f := (·.pack)) (g := (·.pack)) fun _ _ z => z.1
    rw [x, x', o l1, o' l2]
    exact .cons (.n _) (.cons (dp_dl (g.mono fun _ _ _ _ z => z.2)) (.cons (dp_dBlk (srtB_perm _) (g1.mono fun _ _ _ _ => LP.dp) (srtB_perm _))
      (.cons (c.owedP (srtB_perm _) g1 (srtB_perm _)) .nil)))
  | forge =>
    cases c.pub.forge k _ _ _ _ _ _ _ _ _ _ _ _ h h'
    obtain ⟨_, _, a, x⟩ := x; obtain ⟨_, _, a', x'⟩ := x'
    rw [inp_at a, inp_at a'] at i
    obtain ⟨i1, i2⟩ := pr_cons.1 (pr_cons.1 i).2
    have g := (pr_dBlk.1 ((pr_cons.1 i2).1.mono fun _ _ _ _ => c.sup))
    have i1 := pr_n.1 i1
    split at x <;> rename_i ok <;> simp only [ok, ite_true, Bool.false_eq_true, ite_false] at x'
    · obtain ⟨_, o, x⟩ := x; obtain ⟨_, o', x'⟩ := x'
      rw [x, x', o l1, o' l2, i1]; exact .cons (.n _) (.cons .nil (.cons (.set (dp_blk g) (.refl _)) (.cons (c.owed (g.mono fun _ _ _ _ z => ⟨_, z, .refl _⟩)) .nil)))
    · rw [x, x', i1]; exact .cons (.n _) (.cons (.set (dp_blk g) (.refl _)) .nil)
  | credit => rw [c.T.credit _ _ _ _ _ h, c.T'.credit _ _ _ _ _ h']; exact .n _
  | offer =>
    obtain ⟨_, _, _, a, _, x⟩ := x; obtain ⟨_, _, _, a', _, x'⟩ := x'
    rw [inp_at a, inp_at a'] at i; rw [x, x']
    exact .cons (.w (.base ⟨_, _, .relO, ⟨_, .relO h, ⟨_, rfl, .inr (.inl ⟨by omega, _, _, h⟩)⟩, .rel _⟩, _, .relO h', ⟨_, rfl, .inr (.inl ⟨by omega, _, _, h'⟩)⟩, .rel _⟩))
      (dp_pack (pr_pack.1 ((pr_cons.1 (pr_cons.1 i).2).1.mono fun _ _ _ _ => c.sup)))
  | deliver =>
    obtain ⟨_, a, x⟩ := x; obtain ⟨_, a', x'⟩ := x'
    rw [inp_at a, inp_at a'] at i; rw [x, x']
    exact c.up (pr_cons.1 (pr_cons.1 (pr_cons.1 i).2).2).1 (flat_note _)
  | pk w =>
    obtain ⟨_, a, x, _⟩ := x; obtain ⟨_, a', x', _⟩ := x'
    rw [x, x']; exact .w (.base ⟨_, _, .pk w, ⟨_, .pk, ⟨k, by omega, .inl h⟩, a⟩, _, .pk, ⟨k, by omega, .inl h'⟩, a'⟩)
  | @got j => rw [x l1, x' l2]; exact c.up (c.pub.got j) (by cases p.w.got[j]?; trivial; exact flat_note _)
  | @out r j r' j' =>
    rw [x.2, x'.2]
    cases u : noteAt p.w (.out r j) with
    | some n => obtain ⟨_, _, _, z, u', g⟩ := c.outS h u; cases h'.symm.trans z; rw [u']; exact (pr_note.2 g).dp (flat_note _)
    | none =>
      cases u' : noteAt q.w (.out r' j') with
      | some n => obtain ⟨_, _, _, z, w, _⟩ := c.symm.outS h' u'; cases h.symm.trans z; cases u.symm.trans w
      | none => exact .n _
  | ask s s' r lo hi =>
    simp only [EntIs, s, s', ite_true] at x x'
    rw [x, x', lo, hi]; exact .cons (dp_roles r) (dp_same (fun _ => .n _) _)
  | agg => rw [show ent p k = .nil from x, show ent q k = .nil from x']; exact .nil
end Cx
end LedgerRules.Criterion.UnseenPacks
