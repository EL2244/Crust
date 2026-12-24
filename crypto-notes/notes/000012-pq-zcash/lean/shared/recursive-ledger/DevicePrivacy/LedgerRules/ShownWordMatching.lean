import DevicePrivacy.LedgerRules.WidePlayPacks
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The matching of shown words of two plain plays: total, within what was seen, and not told apart by any test. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles} {π S}
inductive PM (π : Nat → Nat → Prop) : Plc → Plc → Prop
  | A {r r' j} : π (3 * r) (3 * r') → PM π (.A r j) (.A r' j)
  | g {r r' t b} : π (3 * r) (3 * r') → PM π (.g r t b) (.g r' t b)
  | rcm {r r' t} : π (3 * r) (3 * r') → PM π (.rcm r t) (.rcm r' t)
  | cmF {r r'} : π (3 * r) (3 * r') → PM π (.cmF r) (.cmF r')
  | rcmF {r r'} : π (3 * r) (3 * r') → PM π (.rcmF r) (.rcmF r')
  | memo {r r' i} : π (3 * r) (3 * r') → PM π (.memo r i) (.memo r' i)
  | relV {r r'} : π (3 * r) (3 * r') → PM π (.relV r) (.relV r')
  | pw {r r'} : π (3 * r) (3 * r') → PM π (.pw r) (.pw r')
  | relO {k} : PM π (.relO k) (.relO k)
  | pk {a b} : π (keyN a) (keyN b) → PM π (.pk a) (.pk b)
theorem PM.flip {s s'} (h : PM π s s') : PM (flip π) s' s := by cases h <;> constructor <;> assumption
theorem plan_fn (b : Bij π) {r s t : Nat} (x : π (3 * r) (3 * s)) (y : π (3 * r) (3 * t)) : s = t := by have := (b _ _ _ _ x y).1 rfl; omega
theorem PM.fn (b : Bij π) {s u v} (x : PM π s u) (y : PM π s v) : u = v := by
  cases x <;> cases y <;> try rfl
  case pk.pk x _ y => rw [keyN_inj ((b _ _ _ _ x y).1 rfl)]
  all_goals (rename_i x _ y; rw [plan_fn b x y])
def M (p q : KP P two R accts roles) (π : Nat → Nat → Prop) (h : Nat) (a b : Term) : Prop := ∃ s s', PM π s s' ∧ PV p h s a ∧ PV q h s' b
theorem M.flip {h a b} (x : M p q π h a b) : M q p (flip π) h b a := let ⟨s, s', u, v, w⟩ := x; ⟨s', s, u.flip, w, v⟩
theorem Out.mono {h h' r f e} (l : h ≤ h') (x : Out p h r f e) : Out p h' r f e :=
  let ⟨k, j, v, a, b, c, d⟩ := x; ⟨k, j, v, a, b, Nat.lt_of_lt_of_le c l, d⟩
theorem Shown.mono {h h' ν} (l : h ≤ h') (x : Shown p h ν) : Shown p h' ν := by
  have up : ∀ {k}, k < h → k < h' := fun c => Nat.lt_of_lt_of_le c l
  cases ν with
  | A | cm => exact let ⟨f, e, x⟩ := x; ⟨f, e, x.mono l⟩
  | memo => exact let ⟨⟨f, e, x⟩, y⟩ := x; ⟨⟨f, e, x.mono l⟩, y⟩
  | nf => exact let ⟨f, e, x, y⟩ := x; ⟨f, e, x.mono l, y⟩
  | pad => exact x.imp (fun ⟨f, e, x⟩ => ⟨f, e, x.mono l⟩) fun ⟨k, a, b⟩ => ⟨k, up a, b⟩
  | rcm => exact x.imp (fun ⟨f, e, n, x, y⟩ => ⟨f, e, n, x.mono l, y⟩) fun ⟨k, a, b⟩ => ⟨k, up a, b⟩
  | cmF => exact let ⟨e, x⟩ := x; ⟨e, x.mono l⟩
  | rcmF => exact let ⟨f, e, n, x, y⟩ := x; ⟨f, e, n, x.mono l, y⟩
  | rel => exact let ⟨k, e, x⟩ := x; ⟨k, e, x.imp (fun ⟨k, a, b⟩ => ⟨k, up a, b⟩) (.imp (fun ⟨a, b⟩ => ⟨up a, b⟩) fun ⟨a, k, b, c⟩ => ⟨a, k, up b, c⟩)⟩
  | pk => exact let ⟨k, a, b⟩ := x; ⟨k, up a, b⟩
  | pw => exact let ⟨k, e, j, a, b⟩ := x; ⟨k, e, j, up a, b⟩
theorem M.mono {h h' a b} (l : h ≤ h') (x : M p q π h a b) : M p q π h' a b :=
  let ⟨s, s', u, ⟨ν, a1, a2, a3⟩, μ, b1, b2, b3⟩ := x; ⟨s, s', u, ⟨ν, a1, a2.mono l, a3⟩, μ, b1, b2.mono l, b3⟩
theorem Opaque.anti {T T' : Term → Prop} (m : ∀ x, T' x → T x) {a} (o : Opaque T a) : Opaque T' a := by
  cases a with
  | h g a => exact let ⟨x, u, v⟩ := o; ⟨x, u, fun d => v (d.mono fun y t => .base (m y t))⟩
  | _ => exact o
section
variable {k j v k1 r f an e d n y ht a h} (s : Sh p k j v k1 r f an e d n y ht a) (l : k < h)
include s l
theorem Sh.slot {t : Nat} {g} (u : (bodyOf p d n f e).pairs[t]? = some g) : PV p h (.g r t false) g.1 ∧ PV p h (.g r t true) g.2 := by
  obtain ⟨⟨x, i⟩, u', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ u)
  replace u := u'
  cases sp : x.sp <;> simp only [pairOf, sp, Bool.false_eq_true, ite_false, ite_true]
  · have o : OutAt p r t x.nt := ⟨_, _, _, _, s.has.shut, u, sp, rfl⟩
    exact ⟨⟨_, .cm, ⟨_, _, s.out l⟩, .cm o⟩, _, .pad, .inl ⟨_, _, s.out l⟩, .pad o⟩
  · exact ⟨⟨_, .nf false s.ver, ⟨_, _, s.out l, .inl rfl⟩, .nf _ s.has.shut u sp⟩, _, .nf true s.ver, ⟨_, _, s.out l, .inr rfl⟩, .nf _ s.has.shut u sp⟩
theorem Sh.A {i : Nat} {x} (u : d.pl.q.hd.As[i]? = some x) : PV p h (.A r i) x := ⟨_, .A, ⟨_, _, s.out l⟩, .A s.has.shut u⟩
theorem Sh.memo {i : Nat} {x} (u : d.pl.q.hd.memo[i]? = some x) : PV p h (.memo r i) x := by
  refine ⟨_, .memo, ⟨⟨_, _, s.out l⟩, _, _, s.has.shut, (List.getElem?_eq_some_iff.1 u).1⟩, ?_⟩
  rw [s.has.hd] at u
  obtain ⟨i', w, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ u)
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 w
  rw [List.getElem_range]; exact .memo _ _
theorem Sh.cmF : PV p h (.cmF r) (bodyOf p d n f e).cmF := ⟨_, .cmF s.ver, ⟨_, s.out l⟩, .cmF f s.chg⟩
theorem Sh.rel : PV p h (.relV r) ((env p).memo (2 * (k1 + 1) + 1) 0) := ⟨_, .relV s.ver, ⟨_, rfl, .inl ⟨k, l, _, _, _, _, _, _, s.pk, s.ver⟩⟩, .rel _⟩
theorem Sh.pw (t : Sent p k v) : PV p h (.pw r) ((env p).coin (k1 + 1) 63) := ⟨_, .pw s.ver, ⟨_, rfl, k, l, _, _, _, _, _, t, s.ver⟩, .pw _⟩
omit l in
theorem Sh.lens {v' k2 r' d' n' y' a'} (s' : Sh q k j v' k2 r' f an e d' n' y' ht a') (m : Same d d') :
    d.pl.q.hd.As.length = d'.pl.q.hd.As.length ∧ d.pl.q.hd.memo.length = d'.pl.q.hd.memo.length ∧
    (bodyOf p d n f e).pairs.length = (bodyOf q d' n' f e).pairs.length := by
  refine ⟨by rw [s.has.As, s'.has.As, m.num.1], ?_, by simp [bodyOf, s.has.perm.2.1, s'.has.perm.2.1, m.num.1]⟩
  rw [s.has.hd, s'.has.hd]; simp [m.num.2.2.1]
/-- matched versions are related word by word -/
theorem Sh.er {v' k2 r' d' n' y' a'} (s' : Sh q k j v' k2 r' f an e d' n' y' ht a') (m : Same d d') (w : π (3 * r) (3 * r'))
    (z : C2 (M p q π h) a a') : ER (C2 (M p q π h)) (bodyOf p d n f e, ht, a) (bodyOf q d' n' f e, ht, a') := by
  obtain ⟨l1, l2, l3⟩ := s.lens s' m
  refine ⟨⟨?_, ?_, ⟨l1, fun i _ _ u u' => .base ⟨_, _, .A w, s.A l u, s'.A l u'⟩⟩, l2, fun i _ _ u u' => .base ⟨_, _, .memo w, s.memo l u, s'.memo l u'⟩⟩,
    ⟨rfl, rfl, rfl⟩, .base ⟨_, _, .cmF w, s.cmF l, s'.cmF l⟩, ⟨l3, fun i _ _ u u' =>
      ⟨.base ⟨_, _, .g w, (s.slot l u).1, (s'.slot l u').1⟩, .base ⟨_, _, .g w, (s.slot l u).2, (s'.slot l u').2⟩⟩⟩, z⟩
  all_goals (simp only [bodyOf]; rw [s.has.hd, s'.has.hd])
  · simp [m.num.1, m.num.2.1, m.num.2.2.2]
  · exact .num 0
end
theorem some_of {α β} {l : List α} {l' : List β} (e : l.length = l'.length) {i : Nat} (h : i < l.length) : ∃ a b, l[i]? = some a ∧ l'[i]? = some b :=
  ⟨_, _, List.getElem?_eq_getElem h, List.getElem?_eq_getElem (e ▸ h)⟩
variable (c : Cx p q π S)
include c
namespace Cx
theorem slotM {h r t b a f e z pl} (x : PV p h (.g r t b) a) (o : Out p h r f e) (sh : Shut p r z pl) (lt : t < (wired pl).length) :
    ∃ s' w, PM π (.g r t b) s' ∧ PV q h s' w ∧ (h < p.ms.length → C2 S a w) := by
  obtain ⟨k, j, v, k1, an, l, u, y⟩ := o
  obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, s, s', w, sm, _, _, g⟩ := c.verM u y
  cases (sh.eq s.has.shut).2
  obtain ⟨g1, g2, e1, e2⟩ := some_of (s.lens s' sm).2.2 (i := t) (by simpa [bodyOf] using lt)
  cases b
  · exact ⟨_, _, .g w, (s'.slot l e2).1, fun lt => x.fn c.F (s.slot l e1).1 ▸ ((g (by omega)).1.pairs.2 _ _ _ e1 e2).1⟩
  · exact ⟨_, _, .g w, (s'.slot l e2).2, fun lt => x.fn c.F (s.slot l e1).2 ▸ ((g (by omega)).1.pairs.2 _ _ _ e1 e2).2⟩
theorem tot {h s a} (x : PV p h s a) : ∃ s' b, PM π s s' ∧ PV q h s' b ∧ (h < p.ms.length → C2 S a b) := by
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
      exact ⟨_, _, .g w, ⟨_, .pad, .inr ⟨k, l, _, u'⟩, .pad u'.choose_spec.2.2⟩, fun _ => (g (by omega)).2.2.1⟩
  | rcm => cases vl with | rcm z => obtain ⟨_, _, w, o, s', _, _, _, g⟩ := c.openM sh z; exact ⟨_, _, .rcm w, ⟨_, .rcm, s', .rcm o⟩, g⟩
  | rcmF => cases vl with | rcmF z => obtain ⟨_, _, _, w, o, s', _, _, _, _, g⟩ := c.chgM sh z; exact ⟨_, _, .rcmF w, ⟨_, .rcmF, s', .rcmF o⟩, g⟩
  | pk => obtain ⟨_, _, _, w, s', v, g⟩ := c.pkM sh vl; exact ⟨_, _, .pk w, ⟨_, .pk, s', v⟩, g⟩
  | A =>
    obtain ⟨_, _, k, j, v, k1, an, l, u, y⟩ := sh
    obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, s, s', w, sm, _, _, g⟩ := c.verM u y
    cases vl with | A z e =>
    cases (z.eq s.has.shut).2
    obtain ⟨_, b, _, e2⟩ := some_of (s.lens s' sm).1 (lt e)
    exact ⟨_, b, .A w, s'.A l e2, fun _ => (g (by omega)).1.hd.As.2 _ _ _ e e2⟩
  | memo =>
    obtain ⟨⟨_, _, k, j, v, k1, an, l, u, y⟩, _, _, z, i⟩ := sh
    obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, s, s', w, sm, _, _, g⟩ := c.verM u y
    cases (z.eq s.has.shut).2
    obtain ⟨_, b, e, e2⟩ := some_of (s.lens s' sm).2.1 i
    exact ⟨_, b, .memo w, s'.memo l e2, fun _ => x.fn c.F (s.memo l e) ▸ (g (by omega)).1.hd.memo.2 _ _ _ e e2⟩
  | cmF =>
    obtain ⟨_, k, j, v, k1, an, l, u, y⟩ := sh
    obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, s, s', w, sm, _, _, g⟩ := c.verM u y
    exact ⟨_, _, .cmF w, s'.cmF l, fun _ => x.fn c.F (s.cmF l) ▸ (g (by omega)).1.cmF⟩
  | pw y0 =>
    obtain ⟨_, e, k, l, v, _, _, _, _, u, y⟩ := sh; cases Nat.succ.inj e; obtain ⟨_, _, y1⟩ := y0
    obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, s, s', w, _⟩ := c.verM u.at y
    obtain ⟨_, _, y⟩ := y; cases y.symm.trans y1
    obtain ⟨u', g⟩ := c.sentM u s'.pk s.pack s'.pack
    rw [s.eq.2.2.2.2.2, s'.eq.2.2.2.2.2, wire_leaf, wire_leaf] at g
    exact ⟨_, _, .pw w, s'.pw l u', fun _ => x.fn c.F (s.pw l u) ▸ (pr_piece.1 (lr_cons.1 (pr_parts.1 (g (by omega)))).1).1⟩
  | relV y0 =>
    obtain ⟨_, e, ⟨k, l, j, v, _, _, _, _, u, y⟩ | ⟨_, _, _, y⟩ | ⟨⟨_, _, _, _, _, y⟩, _⟩⟩ := sh <;> cases Nat.succ.inj e <;> obtain ⟨_, _, y1⟩ := y0
    · obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, s, s', w, sm, _, _, g⟩ := c.verM u y
      obtain ⟨_, _, y⟩ := y; cases y.symm.trans y1
      exact ⟨_, _, .relV w, s'.rel l, fun _ => x.fn c.F (s.rel l) ▸ (g (by omega)).2⟩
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
      refine ⟨_, _, .relO, ⟨_, .relO z, ⟨_, rfl, .inr (.inl ⟨l, _, _, z⟩)⟩, .rel _⟩, fun _ => ?_⟩
      obtain ⟨_, _, _, _, _, x1⟩ := c.F.ent _ _ y0; obtain ⟨_, _, _, _, _, x2⟩ := c.F'.ent _ _ z
      have := c.pub.ent _ (Nat.lt_of_le_of_lt l ‹_›)
      rw [x1, x2] at this; cases vl; exact pr_w.1 (pr_cons.1 this).1
  | relA y0 =>
    obtain ⟨_, y1⟩ := id y0
    obtain ⟨_, e, ⟨_, _, _, _, _, _, _, _, _, _, _, y⟩ | ⟨_, _, _, y⟩ | ⟨_, k, l, j, v, y, u, py, ry⟩⟩ := sh <;> cases Nat.succ.inj e
    · cases y.symm.trans y1
    · cases y.symm.trans y1
    obtain ⟨k', _, md⟩ := c.F.pack k j v y u py
    obtain ⟨v', y', u', py', r, g⟩ := c.showR u py md fun _ _ _ _ x => by
      obtain ⟨_, _, _, _, _, z, _, _, _, _, e, _⟩ := c.F.ver _ _ _ _ _ _ x
      cases py.symm.trans z; cases Nat.succ.inj (ry.symm.trans e); obtain ⟨_, _, x⟩ := x; cases x.symm.trans y1
    have r := r.rel; rw [ry] at r g; generalize ry' : y'.rel = t at r g
    cases r with
    | ver s => obtain ⟨_, _, x⟩ := s.ver; cases x.symm.trans y1
    | off x => cases x.symm.trans y1
    | agg _ x => exact ⟨_, _, .relO, ⟨_, .relA x, ⟨_, rfl, .inr (.inr ⟨⟨_, _, _, _, x⟩, k, l, j, v', y', u', py', ry'⟩)⟩, .rel _⟩,
        fun _ => by cases vl; exact pr_w.1 (g (by omega))⟩
theorem sub {h a b} (l : h < p.ms.length) (x : M p q π h a b) : C2 S a b := by
  obtain ⟨s, s', u, v, w⟩ := x; obtain ⟨_, _, u', w', g⟩ := c.tot v
  cases u.fn c.bij u'; exact w'.fn c.F' w ▸ g l
/-- what was seen lies inside the matching -/
theorem sup {a b} (x : C2 S a b) : C2 (M p q π p.ms.length) a b := x.mono fun a b s => by
  have n : 0 < p.ms.length := by obtain ⟨k, h | h⟩ := (c.old a b s).1 <;> omega
  obtain ⟨b', r⟩ := Cl.lift (S := M p q π (p.ms.length - 1)) (fun x v => let ⟨s, v⟩ := v.pv; let ⟨s', y, u, w, _⟩ := c.tot v
    ⟨y, .base ⟨s, s', u, v, w⟩⟩) (c.old_der (c.old a b s).1)
  cases (c.u _ _ _ _ (.base s) (r.mono fun _ _ m => c.sub (by omega) m)).1 rfl
  exact r.mono fun _ _ m => .base (m.mono (by omega))
theorem pos {h r f e} (o : Out p h r f e) : 0 < p.ms.length := let ⟨_, _, _, _, _, _, u, _⟩ := o; Nat.zero_lt_of_lt (c.at_lt u)
theorem nr (n0 : 0 < p.ms.length) {r t n} (s : Shown p p.ms.length (.rcm r t)) (o : OutAt p r t n) : ∃ r' n', π (3 * r) (3 * r') ∧ OutAt q r' t n' ∧
    NR (C2 (M p q π p.ms.length)) n n' ∧ (acct p n.pk = none → acct q n'.pk = none) := by
  obtain ⟨r', n', w, o', s', v, km, sh, _⟩ := c.openM s o
  have pad : ∀ {p : KP P two R accts roles} {h r}, Shown p h (.rcm r t) → Shown p h (.pad r t) := fun s => s.imp_left fun ⟨f, e, _, x, _⟩ => ⟨f, e, x⟩
  refine ⟨r', n', w, o', ⟨v, ?_, .base ⟨_, _, .g w, ⟨_, .pad, pad s, .pad o⟩, _, .pad, pad s', .pad o'⟩,
    .base ⟨_, _, .rcm w, ⟨_, .rcm, s, .rcm o⟩, _, .rcm, s', .rcm o'⟩⟩, fun z => (c.hk n0 km z).1⟩
  obtain ⟨a, b, u, u', m⟩ | ⟨u, _⟩ := id km
  · obtain ⟨_, _, _, m', s2, v2, _⟩ := c.pkM (sh a u) (acct_some u).2
    cases keyN_inj ((c.bij _ _ _ _ m m').1 rfl)
    exact .base ⟨_, _, .pk m, ⟨_, .pk, sh a u, (acct_some u).2⟩, _, .pk, s2, (acct_some u').2⟩
  · exact c.sup (c.hk n0 km u).2
theorem nrF {r n} (s : Shown p p.ms.length (.rcmF r)) (o : ChgOf p r n) : ∃ r' n', π (3 * r) (3 * r') ∧ ChgOf q r' n' ∧
    Shown q p.ms.length (.rcmF r') ∧ ∀ f, NR (C2 (M p q π p.ms.length)) (atFee n f) (atFee n' f) := by
  obtain ⟨r', n', j, w, o', s', v, k, a, a', _⟩ := c.chgM s o
  have sa : ∀ {p : KP P two R accts roles} {h r}, Shown p h (.rcmF r) → Shown p h (.A r j) := fun ⟨f, e, _, x, _⟩ => ⟨f, e, x⟩
  exact ⟨r', n', w, o', s', fun f => ⟨by simp only [atFee, v], c.sup k, .base ⟨_, _, .A w, ⟨_, .A, sa s, a⟩, _, .A, sa s', a'⟩,
    .base ⟨_, _, .rcmF w, ⟨_, .rcmF, s, (Val.rcmF o :)⟩, _, .rcmF, s', (Val.rcmF o' :)⟩⟩⟩
theorem half {a b} (x : M p q π p.ms.length a b) : Built (M p q π p.ms.length) a b ∨ Opaque (Vals p p.ms.length) a := by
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
    obtain ⟨d, n, _, _, _, _, _, r', d', n', _, _, s1, s2, w', _⟩ := c.verM z x
    cases plan_fn c.bij w w0; cases plan_fn c.bij w w'; cases o'.eq s2.chg
    cases y.fn c.F' (s2.cmF l); exact nb (g f).cm
theorem rep {h a b a' b'} (x : M p q π h a b) (y : M p q π h a' b') (e : a = a') : b = b' := by
  obtain ⟨_, _, u, v, w⟩ := x; obtain ⟨_, _, u', v', w'⟩ := y
  cases v.inj c.F c.T (e ▸ v'); cases u.fn c.bij u'; exact w.fn c.F' w'
theorem biU : BiU (M p q π p.ms.length) := by
  refine biU_of_pres (fun a b => M p q π p.ms.length a b ∧ Opaque (Vals p p.ms.length) a ∧ Opaque (Vals q p.ms.length) b) (fun a b x => ?_)
    (fun a b x => ⟨x.2.1.anti fun _ ⟨_, _, _, _, v, _⟩ => v.vals, x.2.2.anti fun _ ⟨_, _, _, _, _, v⟩ => v.vals⟩)
    fun _ _ _ _ x y => ⟨c.rep x.1 y.1, c.symm.rep x.1.flip y.1.flip⟩
  rcases c.half x with h | h; exact .inl h
  have := c.symm.half (c.pub.len ▸ x.flip); rw [← c.pub.len] at this
  exact this.imp (fun g => g.flip.mono fun _ _ m => .base (M.flip m)) fun g => ⟨x, h, g⟩
end Cx
end DevicePrivacy.LedgerRules.Criterion
