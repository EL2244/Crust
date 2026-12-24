import LedgerRules.AlignedTable
import LedgerRules.AlignedFirstClause
import LedgerRules.LastAnswers
/-! Two wide plays with one shape, alike and aligned before the last answer. -/
namespace LedgerRules.Criterion.UnseenPacks
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
section
variable {p q : KP P two R accts roles} {π : Nat → Nat → Prop}
def PV (p : KP P two R accts roles) (h : Nat) (s : Plc) (a : Term) : Prop := ∃ ν, Nm p s ν ∧ Shown p h ν ∧ Val p ν a
theorem PV.vals {h s a} (x : PV p h s a) : Vals p h a := let ⟨ν, _, u, v⟩ := x; ⟨ν, u, v⟩
theorem Vals.pv {h a} (x : Vals p h a) : ∃ s, PV p h s a := by
  obtain ⟨ν, u, v⟩ := x
  have : ∃ s, Nm p s ν := by
    cases ν with
    | nf r t e => obtain ⟨_, _, ⟨_, _, _, _, _, _, _, y⟩, rfl | rfl⟩ := u; exact ⟨_, .nf false y⟩; exact ⟨_, .nf true y⟩
    | cmF => obtain ⟨_, _, _, _, _, _, _, _, y⟩ := u; exact ⟨_, .cmF y⟩
    | rel => obtain ⟨_, rfl, ⟨_, _, _, _, _, _, _, _, _, y⟩ | ⟨_, _, _, y⟩ | ⟨⟨_, _, _, _, y⟩, _⟩⟩ := u; exact ⟨_, .relV y⟩; exact ⟨_, .relO y⟩; exact ⟨_, .relA y⟩
    | _ => exact ⟨_, by constructor⟩
  exact let ⟨s, n⟩ := this; ⟨s, ν, n, u, v⟩
def M (p q : KP P two R accts roles) (π : Nat → Nat → Prop) (h : Nat) (a b : Term) : Prop := ∃ s s', PM π s s' ∧ PV p h s a ∧ PV q h s' b
theorem M.flip {h a b} (x : M p q π h a b) : M q p (flip π) h b a := let ⟨s, s', u, v, w⟩ := x; ⟨s', s, u.flip, w, v⟩
theorem M.mono {h h' a b} (l : h ≤ h') (x : M p q π h a b) : M p q π h' a b :=
  let ⟨s, s', u, ⟨ν, a1, a2, a3⟩, μ, b1, b2, b3⟩ := x; ⟨s, s', u, ⟨ν, a1, a2.up l, a3⟩, μ, b1, b2.up l, b3⟩
variable (F : Forms p)
include F
theorem PV.fn {h h' s a b} (x : PV p h s a) (y : PV p h' s b) : a = b := by
  obtain ⟨ν, n, _, u⟩ := x; obtain ⟨μ, m, _, v⟩ := y
  cases n <;> cases m <;> try exact u.fn v
  case cm.nf => cases u; exact (kind_clash v ‹_›).elim
  case pad.nf => cases u; exact (kind_clash v ‹_›).elim
  case nf.cm => cases v; exact (kind_clash u ‹_›).elim
  case nf.pad => cases v; exact (kind_clash u ‹_›).elim
  all_goals (rename_i s _ _ _ _ _ _ t _; obtain ⟨rfl, _, _, rfl, _, rfl⟩ := s.eq F t (.inr rfl); exact u.fn v)
theorem PV.inj (T : Table p) {h s s' a} (x : PV p h s a) (y : PV p h s' a) : s = s' := by
  obtain ⟨ν, n, u, v⟩ := x; obtain ⟨μ, m, u', v'⟩ := y
  have e := T.inj h _ _ _ u u' v v'
  cases n <;> cases m <;> injection e <;> try (subst_vars; rfl)
  case nf.nf b s _ _ _ _ _ _ _ b' t e1 e2 e3 =>
    subst e1 e2; obtain ⟨_, _, _, _, _, rfl⟩ := s.eq F t (.inr rfl)
    cases b <;> cases b' <;> first | rfl | (simp at e3)
  case relV.relV s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; obtain ⟨_, _, t⟩ := t; cases s.symm.trans t; rfl
  case relV.relO s _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; cases s.symm.trans t
  case relO.relV s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, t⟩ := t; cases s.symm.trans t
  case relV.relA s _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, s⟩ := s; obtain ⟨_, t⟩ := t; cases s.symm.trans t
  case relA.relV s _ _ _ _ _ _ t e => cases Nat.succ.inj e; obtain ⟨_, _, t⟩ := t; obtain ⟨_, s⟩ := s; cases s.symm.trans t
  all_goals (rename_i e; cases Nat.succ.inj e; rfl)
theorem arg_lt {k w k' r f an e} (a : Arg p k w) (b : Ver p k' w r f an e) : k' < k := by
  obtain ⟨_, _, _, _, c, m⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, _, md, _⟩ := F.agg _ _ _ _ _ c
  obtain ⟨i, l', z⟩ := md w m
  exact F.once _ _ w z (.inl ⟨_, _, _, _, b⟩) ▸ l'
/-- read by a stranger or an honest miner -/
def Rd (p : KP P two R accts roles) (k v : Nat) : Prop := Arg p k v ∨ ∃ b par e vs fs, p.x[k]? = some (.block b par e vs fs true true) ∧ v ∈ vs
omit F in
theorem Rd.seen {k v} (a : Rd p k v) (l : k < p.ms.length) : ∃ k j, Seen p k j v :=
  a.elim (fun a => ⟨_, 0, .inr ⟨⟨k, l, a⟩, .inl rfl⟩⟩) fun ⟨_, _, _, _, _, x, m⟩ => let ⟨j, m⟩ := List.mem_iff_getElem?.1 m; ⟨k, j, .inl (.inr ⟨_, _, _, _, _, x, m⟩)⟩
theorem rd_lt {k w k' r f an e} (a : Rd p k w) (b : Ver p k' w r f an e) : k' < k := a.elim (arg_lt F · b) fun ⟨_, _, _, _, _, x, m⟩ => by
  obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m; obtain ⟨y, _, _, _, _, u, _⟩ := F.ver _ _ _ _ _ _ b
  obtain ⟨_, l, z⟩ := F.pack k j w y (.inr ⟨_, _, _, _, _, x, m⟩) u
  exact F.once _ _ _ z (.inl ⟨_, _, _, _, b⟩) ▸ l
omit F in
theorem args_dm {C x x' e e'} (m : EvM π C x x' e e') {j : Nat} {v} (h : (aggArgs e)[j]? = some v) : ∃ v', (aggArgs e')[j]? = some v' ∧ DM π (shPack x v) (shPack x' v') := by
  cases m <;> try cases h
  · rename_i z _; cases e <;> first | exact z.elim | cases h
  · rename_i dm; rw [aggArgs] at h ⊢; rw [← (dm_map dm).1]; split at h; cases h; rw [if_neg ‹_›]; exact (dm_map dm).2 j v h
  · rename_i dm; exact (dm_map dm).2 j v h
end
structure Cx (p q : KP P two R accts roles) (π : Nat → Nat → Prop) (S : Term → Term → Prop) : Prop where
  g : inPlain p.x = true
  g' : inPlain q.x = true
  F : Forms p
  F' : Forms q
  T : Table p
  T' : Table q
  pub : Pub p q (C2 S)
  pub' : Pub q p (C2 (flip S))
  u : BiU S
  bij : Bij π
  dm : ∀ (k : Nat) e e', p.x[k]? = some e → q.x[k]? = some e' → DM π (shEnt roles p.x e) (shEnt roles q.x e')
  old : ∀ a b, S a b → Old p a ∧ Old q b
  al : AlS p q 1 S
  pb : PubOrd p q (C2 S)
  pb' : PubOrd q p (C2 (flip S))
variable {p q : KP P two R accts roles} {π S} (c : Cx p q π S)
include c
namespace Cx
theorem symm : Cx q p (flip π) (flip S) := ⟨c.g', c.g, c.F', c.F, c.T', c.T, c.pub', c.pub, c.u.flip,
  fun _ _ _ _ x y => (c.bij _ _ _ _ x y).symm, fun k e e' x y => (c.dm k e' e y x).symm, fun a b s => (c.old b a s).symm, c.al.flip c.pub.len, c.pb', c.pb⟩
theorem len : p.x.length = q.x.length := by rw [c.F.len.1, c.F'.len.1, c.pub.len]
theorem lt {k e} (h : p.x[k]? = some e) : k < p.ms.length := c.F.len.1 ▸ (List.getElem?_eq_some_iff.1 h).1
theorem ev {k : Nat} {e} (h : p.x[k]? = some e) : ∃ e', q.x[k]? = some e' ∧ EvM π roles p.x q.x e e' :=
  have := List.getElem?_eq_getElem (c.len ▸ (List.getElem?_eq_some_iff.1 h).1 : k < q.x.length); ⟨_, this, evM_of (c.dm k _ _ h this)⟩
theorem packM {k j v} (h : PackAt p k j v) : ∃ v', PackAt q k j v' ∧ DM π (shPack p.x v) (shPack q.x v') ∧
    ∀ y y', p.w.pack? v = some y → q.w.pack? v' = some y' → k + 1 < p.ms.length →
      (PR (C2 S) ((dPack y.pack).wire p.lt) ((dPack y'.pack).wire q.lt) ∨ (proved p.x v = true → proved q.x v' = true →
        ∀ y ∈ (txD p v).words.zip (txD q v').words, TT S y.1 y.2)) ∧ PR (C2 S) (relW (env p) y.rel) (relW (env q) y'.rel) := by
  rcases h with ⟨tl, e, s, rfl⟩ | ⟨b, par, ep, vs, fs, e, s⟩ <;> obtain ⟨e', a, m⟩ := c.ev e
  · cases m with
    | quiet x => exact nomatch s.symm.trans x
    | send _ s' _ m =>
      refine ⟨_, .inl ⟨_, a, s', rfl⟩, m, fun y y' u u' l => ?_⟩
      have x := c.F.ent k _ e; have x' := c.F'.ent k _ a; have z := c.pub.ent k l
      simp only [EntIs, s, s', u, u', ite_true] at x x'
      obtain ⟨_, _, x⟩ := x; obtain ⟨_, _, x'⟩ := x'
      rw [x, x'] at z; simp only [Doc.list, Doc.wire, pr_cons] at z
      exact ⟨.inl z.2.2.2.1, z.2.2.1⟩
  · cases m with
    | quiet x => exact x.elim
    | mine m =>
      cases (plain_ev c.g' (List.mem_of_getElem? a) :)
      have ln := (dm_map m).1
      obtain ⟨v', s', m⟩ := (dm_map m).2 j v s
      refine ⟨_, .inr ⟨_, _, _, _, _, a, s'⟩, m, fun y y' u u' l => ?_⟩
      obtain ⟨ks, _, w, _, x⟩ := c.F.ent k _ e; obtain ⟨ks', _, w', _, x'⟩ := c.F'.ent k _ a
      have z := c.pub.ent k l
      have at_ : ∀ {α} {f : Nat → Option α} {vs : List Nat} {ks : List α} {j : Nat} {v y}, vs.mapM f = some ks → vs[j]? = some v → f v = some y → ks[j]? = some y :=
        fun w s u => let ⟨_, a, b⟩ := (mapM_at w).get s; Option.some.inj (b.symm.trans u) ▸ a
      rw [x, x'] at z; simp only [Doc.list, Doc.wire, pr_cons, dl, wire_list] at z
      have a1 := at_ w s u; have a2 := at_ w' s' u'
      exact ⟨(Classical.em (vs.length ≤ 1)).imp (fun so => solo_pr ((mapM_at w).1 ▸ so) (List.mem_of_getElem? a1) (List.mem_of_getElem? a2) z.2.2.1)
          fun n => c.al k l _ _ j v v' e a (by rw [aggArgs, if_neg n]; exact s) (by rw [aggArgs, if_neg (ln ▸ n)]; exact s'),
        (pr_dl.1 z.2.1).2 j (relW _ y.rel) (relW _ y'.rel) (get_map _ a1) (get_map _ a2)⟩
theorem same {r r' d d' f an f' an'} (h : Has p r d) (h' : Has q r' d')
    (m : DM π (packD p.x r f an (d.ins, d.outs, d.pub, d.cap, d.chg, d.len, d.ext, d.ord))
      (packD q.x r' f' an' (d'.ins, d'.outs, d'.pub, d'.cap, d'.chg, d'.len, d'.ext, d'.ord))) :
    π (3 * r) (3 * r') ∧ f = f' ∧ an = an' ∧ Same d d' := by
  simp only [packD, Doc.list, dm_cons, dm_w, dm_n, Int.natCast_inj, h.hkE c.F, h'.hkE c.F'] at m
  obtain ⟨a, n, e1, e2, e3, e4, e5, e6, l, g, _⟩ := m
  refine ⟨a, e2, e6, ⟨by rw [h.len, h'.len]; omega, e1, e3, ?_⟩, fun i y u v => ?_, fun z => ?_⟩
  · cases hx : d.ext; cases hy : d'.ext; simp_all
  · obtain ⟨k, w⟩ := List.mem_iff_getElem?.1 ((List.mem_filter (p := fun x : (Option Acct × Nat × Nat) × Nat => x.1.1.isNone)).2
      ⟨List.mem_zipIdx_iff_getElem?.2 (show d.outs[(y, i).2]? = some (y, i).1 from u), by simp [v]⟩)
    obtain ⟨b, w', t⟩ := (dm_map l).2 k _ w
    obtain ⟨w1, w2⟩ := List.mem_filter.1 (List.mem_of_getElem? w')
    simp only [dm_cons, dm_n, Int.natCast_inj] at t
    exact ⟨b.2, b.1, List.mem_zipIdx_iff_getElem?.1 w1, by simpa using w2, t.1, t.2.1, t.2.2.1⟩
  · cases z' : d'.chg <;> simp only [z, z', Option.isNone_none, Option.isNone_some, ite_true, Bool.false_eq_true, ite_false, dm_cons, dm_n, Int.natCast_inj] at g
    · exact ⟨rfl, g.1, g.2.1⟩
    · cases g
theorem before {k j v k1 r f an e} (h : PackAt p k j v) (x : Ver p k1 v r f an e) : k1 < k := by
  obtain ⟨y, _, _, _, _, u, _⟩ := c.F.ver _ _ _ _ _ _ x
  obtain ⟨k', l, z⟩ := c.F.pack k j v y h u
  exact c.F.once _ _ _ z (.inl ⟨_, _, _, _, x⟩) ▸ l
theorem at_lt {k j v} (h : PackAt p k j v) : k < p.ms.length := by
  rcases h with ⟨_, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ <;> exact c.lt e
end Cx
omit c
/-- pack v, shown in event k, is the version of plan r -/
structure Sh (p : KP P two R accts roles) (k j v k1 r f an e : Nat) (d : PD) (n : Note Term) (y) (ht : Nat) (a : Term) : Prop where
  pk : Seen p k j v
  ver : Ver p k1 v r f an e
  has : Has p r d
  chg : ChgOf p r n
  pack : p.w.pack? v = some y
  eq : y.pack = [(bodyOf p d n f e, ht, a)] ∧ y.rel = k1 + 1 ∧ okd p y = true ∧ f < 2 ^ 64 ∧ ∀ i ∈ y.oks, i = d.pl.q.hd.m (symOps p.lt) P
theorem Sh.out {k j v k1 r f an e d n y ht a h} (s : Sh p k j v k1 r f an e d n y ht a) (l : k < h) : Out p h r f e := ⟨_, _, _, _, _, l, s.pk, s.ver⟩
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
omit l in
theorem Sh.lens {k' j' v' k2 r' d' n' y' a'} (s' : Sh q k' j' v' k2 r' f an e d' n' y' ht a') (m : Same d d') :
    d.pl.q.hd.As.length = d'.pl.q.hd.As.length ∧ d.pl.q.hd.memo.length = d'.pl.q.hd.memo.length ∧
    (bodyOf p d n f e).pairs.length = (bodyOf q d' n' f e).pairs.length := by
  refine ⟨by rw [s.has.As, s'.has.As, m.num.1], ?_, by simp [bodyOf, s.has.perm.2.1, s'.has.perm.2.1, m.num.1]⟩
  rw [s.has.hd, s'.has.hd]; simp [m.num.2.2.1]
/-- matched versions are related word by word -/
theorem Sh.er {k' j' v' k2 r' d' n' y' a'} (s' : Sh q k' j' v' k2 r' f an e d' n' y' ht a') (m : Same d d') (w : π (3 * r) (3 * r'))
    (l' : k' < h) {t b b'} (z : C2 (M p q π h) b b') : ER (C2 (M p q π h)) (bodyOf p d n f e, t, b) (bodyOf q d' n' f e, t, b') := by
  obtain ⟨l1, l2, l3⟩ := s.lens s' m
  refine ⟨⟨?_, ?_, ⟨l1, fun i _ _ u u' => .base ⟨_, _, .A w, s.A l u, s'.A l' u'⟩⟩, l2, fun i _ _ u u' => .base ⟨_, _, .memo w, s.memo l u, s'.memo l' u'⟩⟩,
    ⟨rfl, rfl, rfl⟩, .base ⟨_, _, .cmF w, s.cmF l, s'.cmF l'⟩, ⟨l3, fun i _ _ u u' =>
      ⟨.base ⟨_, _, .g w, (s.slot l u).1, (s'.slot l' u').1⟩, .base ⟨_, _, .g w, (s.slot l u).2, (s'.slot l' u').2⟩⟩⟩, z⟩
  all_goals (simp only [bodyOf]; rw [s.has.hd, s'.has.hd])
  · simp [m.num.1, m.num.2.1, m.num.2.2.2]
  · exact .num 0
/-- every word of the body is named -/
theorem Sh.named : ∀ x ∈ (dBody (bodyOf p d n f e)).words, x = .num 0 ∨ Vals p h x := by
  refine dq_body.2 ⟨dq_hd.2 ⟨.inl (by simp only [bodyOf]; rw [s.has.hd]), fun x m => ?_, fun x m => ?_⟩, .inr (s.cmF l).vals, fun g m => ?_⟩ <;>
    obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  · exact .inr (s.A l m).vals
  · exact .inr (s.memo l m).vals
  · exact ⟨.inr (s.slot l m).1.vals, .inr (s.slot l m).2.vals⟩
end
theorem Sh.tx {k j v k1 r f an e d n y ht a} (s : Sh p k j v k1 r f an e d n y ht a) : txD p v = .list [dBody (bodyOf p d n f e)] := by
  rw [txD, s.pack]; show Doc.list (List.map dBody (List.map (·.1) y.pack ++ [])) = _; erw [s.eq.1]; rfl
theorem AlignedPlays.proved {k v r f an e} (x : Ver p k v r f an e) : proved p.x v = true :=
  let ⟨_, _, x⟩ := x; List.any_eq_true.2 ⟨_, List.mem_of_getElem? x, beq_self_eq_true v⟩
include c
namespace Cx
theorem seen_le {Q k j v} (h : Via p Q k j v) : k ≤ p.ms.length := by
  rcases h with h | ⟨_, h | ⟨_, _, _, h, _⟩⟩
  · exact Nat.le_of_lt (c.at_lt h)
  · exact Nat.le_of_eq h
  · exact Nat.le_of_lt (c.at_lt h)
theorem argM {k v} (h : Arg p k v) : ∃ v', Arg q k v' ∧ DM π (shPack p.x v) (shPack q.x v') ∧ k < p.ms.length ∧
    (k + 1 < p.ms.length → proved p.x v = true → proved q.x v' = true → ∀ y ∈ (txD p v).words.zip (txD q v').words, TT S y.1 y.2) := by
  obtain ⟨_, _, _, _, ⟨_, x⟩, m⟩ := h
  obtain ⟨_, z, ev⟩ := c.ev x
  cases ev with
  | quiet x => exact x.elim
  | agg _ _ dm =>
    cases (plain_ev c.g' (List.mem_of_getElem? z) :)
    obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m; obtain ⟨v', m', d⟩ := (dm_map dm).2 i v m
    exact ⟨v', ⟨_, _, _, _, ⟨_, z⟩, List.mem_of_getElem? m'⟩, d, c.lt x, fun l => c.al k l _ _ i v v' x z m m'⟩
theorem core {k j v k1 r f an e k' j' v'} (h : Seen p k j v) (x : Ver p k1 v r f an e) (h' : Seen q k' j' v') (m : DM π (shPack p.x v) (shPack q.x v'))
    (b : k1 + 1 < p.ms.length) : ∃ d n y ht a k2 r' d' n' y' a', Sh p k j v k1 r f an e d n y ht a ∧ Sh q k' j' v' k2 r' f an e d' n' y' ht a' ∧
      π (3 * r) (3 * r') ∧ Same d d' ∧ Same d' d ∧ C2 S a a' := by
  obtain ⟨y, _, _, n, nd, u1, u2, u3, u4, u5, u6, u7, u8, u9, ua, ub⟩ := c.F.ver _ _ _ _ _ _ x
  obtain ⟨d, rfl, rfl, hs⟩ := c.F.has u2
  rw [hs.packE c.F x] at m
  rcases pack_or c.g' v' with ⟨k2, r', f', an', e', x'⟩ | w
  · obtain ⟨y', _, _, n', nd', w1, w2, w3, w4, w5, w6, w7, w8, w9, _, wb⟩ := c.F'.ver _ _ _ _ _ _ x'
    obtain ⟨d', rfl, rfl, hs'⟩ := c.F'.has w2
    rw [hs'.packE c.F' x'] at m
    obtain ⟨a, rfl, rfl, s⟩ := c.same hs hs' m
    obtain ⟨l, g⟩ := c.pub.anc an nd nd' (ua.imp_right fun ⟨j, l, r⟩ => ⟨j, by omega, r⟩) u4 w4
    rw [← l] at w5 w7; cases w7.trans u7.symm
    exact ⟨d, n, y, _, _, k2, r', d', n', y', _, ⟨h, x, hs, u3, u1, u5, u6, u9, u8, ub⟩, ⟨h', x', hs', w3, w1, w5, w6, w9, w8, wb⟩, a, s,
      (c.symm.same hs' hs m.symm).2.2.2, g⟩
  · rw [w] at m; cases m
/-- a shown word of an earlier entry has a partner -/
theorem partner {h ν a} (l : h < p.ms.length) (s : Shown p h ν) (v : Val p ν a) : ∃ b, C2 S a b :=
  let ⟨k, g, m⟩ := c.T.vis h (Nat.le_of_lt l) ν a s v; let ⟨b, _, r⟩ := (c.pub.ent k (by omega)).left a (mem_wire.2 m); ⟨b, r⟩
theorem hq {k j v k1 r f an e d n y ht a} (s : Sh q k j v k1 r f an e d n y ht a) : k < p.ms.length + 1 := Nat.lt_succ_of_le (c.pub.len ▸ c.symm.seen_le s.pk)
theorem hp {k j v k1 r f an e d n y ht a} (s : Sh p k j v k1 r f an e d n y ht a) : k < p.ms.length + 1 := Nat.lt_succ_of_le (c.seen_le s.pk)
/-- aligned arguments agree with every test -/
theorem tt {k j v k1 r f an e d n y ht a k' j' v' k2 r' d' n' y' a'} (s : Sh p k j v k1 r f an e d n y ht a) (s' : Sh q k' j' v' k2 r' f an e d' n' y' ht a')
    (w : π (3 * r) (3 * r')) (m : Same d d') (z : ∀ y ∈ (txD p v).words.zip (txD q v').words, TT S y.1 y.2) :
    PR (TT S) (dBody (bodyOf p d n f e)) (dBody (bodyOf q d' n' f e)) := by
  rw [s.tx, s'.tx] at z
  exact pr_iff.2 ⟨(pr_iff.1 (pr_cons.1 (pr_ent.2 (s.er (c.hp s) s' m w (c.hq s') (t := 0) (.num 0)))).1).1, by simpa [Doc.list, Doc.words] using z⟩
theorem verM {k j v k1 r f an e} (h : Seen p k j v) (x : Ver p k1 v r f an e) : ∃ d n y ht a v' k2 r' d' n' y' a' k' j',
    Sh p k j v k1 r f an e d n y ht a ∧ Sh q k' j' v' k2 r' f an e d' n' y' ht a' ∧ π (3 * r) (3 * r') ∧ Same d d' ∧ Same d' d ∧ C2 S a a' ∧
    (k + 1 < p.ms.length → ER (C2 S) (bodyOf p d n f e, ht, a) (bodyOf q d' n' f e, ht, a')) := by
  rcases id h with u | ⟨⟨k0, l0, u⟩, _⟩
  · obtain ⟨v', h', m, z⟩ := c.packM u
    obtain ⟨d, n, y, _, _, _, _, _, _, y', _, s, s', a, b, b', g⟩ := c.core h x (.inl h') m (by have := c.before u x; have := c.at_lt u; omega)
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, s, s', a, b, b', g, fun l => ?_⟩
    rcases (z y y' s.pack s'.pack l).1 with this | z
    · rw [s.eq.1, s'.eq.1, wire_one, wire_one] at this
      exact (lr_cons.1 (pr_pack.1 this)).1
    refine pr_ent.1 (.cons ?_ (.cons (.n _) (.cons (.w g) .nil)))
    refine (c.tt s s' a b (z (AlignedPlays.proved x) (AlignedPlays.proved s'.ver))).mono fun i mi _ _ t => ?_
    obtain ⟨o, r⟩ : ∃ o, C2 S i o := (s.named (Nat.lt_succ_self k) i mi).elim (fun e => ⟨_, by rw [e]; exact .num 0⟩) fun ⟨_, a, b⟩ => c.partner l a b
    exact (t _ _ r).1 rfl ▸ r
  · obtain ⟨v', u', m, lt, z⟩ := c.argM u
    obtain ⟨d, n, y, _, _, _, _, _, _, y', _, s, s', a, b, b', g⟩ := c.core h x (j' := 0) (.inr ⟨⟨k0, c.pub.len ▸ lt, u'⟩, .inl rfl⟩) m
      (by have := arg_lt c.F u x; omega)
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, s, s', a, b, b', g, fun l => pr_ent.1 (.cons ?_ (.cons (.n _) (.cons (.w g) .nil)))⟩
    refine (c.tt s s' a b (z (by omega) (AlignedPlays.proved x) (AlignedPlays.proved s'.ver))).mono fun i mi _ _ t => ?_
    obtain ⟨o, r⟩ : ∃ o, C2 S i o := (s.named (Nat.lt_succ_self k) i mi).elim (fun e => ⟨_, by rw [e]; exact .num 0⟩) fun ⟨_, a, b⟩ => c.partner l a b
    exact (t _ _ r).1 rfl ▸ r
theorem pos {h r f e} (o : Out p h r f e) : 0 < p.ms.length := let ⟨_, _, _, _, _, _, _, _, _, u⟩ := o; Nat.zero_lt_of_lt (c.lt u)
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
/-- the seal ties the partner of rcm -/
theorem tie {n n' : Note Term} {x} (v : n.v = n'.v) (a : C2 S n.pk n'.pk) (b : C2 S n.psi n'.psi) (r : C2 S n.rcm x)
    (m : C2 S (n.cm (symOps p.lt)) (n'.cm (symOps q.lt))) : C2 S n.rcm n'.rcm :=
  cm_rcm ((c.u _ _ _ _ (NR.cm (lt := p.lt) (lt' := q.lt) (b := { n' with rcm := x }) ⟨v, a, b, r⟩).c2 m).1 rfl) ▸ r
theorem openM {h r t n} (s : Shown p h (.rcm r t)) (o : OutAt p r t n) : ∃ r' n', π (3 * r) (3 * r') ∧ OutAt q r' t n' ∧ Shown q (p.ms.length + 1) (.rcm r' t) ∧
    n.v = n'.v ∧ KeyM p q π n.pk n'.pk ∧ (∀ a, acct p n.pk = some a → Shown p h (.pk a)) ∧ (h < p.ms.length → C2 S n.rcm n'.rcm) := by
  rcases id s with ⟨f, e, _, ⟨k, j, v, k1, an, l, u, x⟩, o1, z⟩ | ⟨k, l, _, u⟩
  · cases o1.eq o
    obtain ⟨d, _, _, _, _, _, _, r', d', _, _, _, _, _, a, a', w, sm, _, _, g⟩ := c.verM u x
    obtain ⟨i, y, e1, e2, _, e3, ky⟩ := a.has.outAt o
    have y0 : y.1 = none := ky.1.symm.trans z
    obtain ⟨i', y', e2', y0', e4, e5, e6⟩ := sm.hos i y e2 y0
    obtain ⟨n', o', _, e3', ky'⟩ := a'.has.outOf e2'
    rw [← e6, a.has.idx e1] at o'
    rw [y0] at ky; rw [y0'] at ky'
    have km : KeyM p q π _ _ := keyM_none ky ky' e4
    have ev : n.v = n'.v := by rw [e3, e3', e5]
    refine ⟨r', n', w, o', .inl ⟨_, _, _, a'.out (c.hq a'), o', ky'.1⟩, ev, km, fun b w => (nomatch z.symm.trans w), fun lt => ?_⟩
    obtain ⟨_, pr⟩ := c.partner lt s (.rcm o)
    have := (g (by omega)).pairs.2 t _ _ (a.has.pair o) (a'.has.pair o')
    exact c.tie ev (c.hk (by omega) km z).2 this.2 pr this.1
  · obtain ⟨r', n', u', w, ev, km, g⟩ := c.noteM u
    cases u.choose_spec.2.2.eq o
    exact ⟨r', n', w, u'.choose_spec.2.2, .inr ⟨k, Nat.lt_succ_of_lt (c.lt u.choose_spec.1), _, u'⟩, ev, km, fun a z => ⟨k, l, .inr ⟨_, _, _, u, z⟩⟩, fun lt => (g (by omega)).2.2.2⟩
theorem chgM {h r n} (s : Shown p h (.rcmF r)) (o : ChgOf p r n) : ∃ r' n' j, π (3 * r) (3 * r') ∧ ChgOf q r' n' ∧ Shown q (p.ms.length + 1) (.rcmF r') ∧
    n.v = n'.v ∧ C2 S n.pk n'.pk ∧ Val p (.A r j) n.psi ∧ Val q (.A r' j) n'.psi ∧ (h < p.ms.length → C2 S n.rcm n'.rcm) := by
  obtain ⟨f, e, _, ⟨k, j, v, k1, an, l, u, x⟩, o1, z⟩ := id s
  cases o1.eq o
  obtain ⟨d, _, _, _, _, _, _, r', d', n', _, _, _, _, a, a', w, sm, _, _, g⟩ := c.verM u x
  cases a.chg.eq o
  obtain ⟨v1, ky, ps⟩ := a.has.chgIs o; obtain ⟨v1', ky', ps'⟩ := a'.has.chgIs a'.chg
  have y0 : d.chg = none := ky.1.symm.trans z
  obtain ⟨y0', e4, e5⟩ := sm.chg y0
  rw [y0] at ky; rw [y0'] at ky'; rw [← sm.num.1] at ps'
  have ev : n.v = n'.v := by rw [v1, v1', e5]
  have pk := (c.hk (c.pos (a.out l)) (keyM_none ky ky' e4) z).2
  refine ⟨r', n', _, w, a'.chg, ⟨_, _, _, a'.out (c.hq a'), a'.chg, ky'.1⟩, ev, pk, .A a.has.shut ps, .A a'.has.shut ps', fun lt => ?_⟩
  obtain ⟨_, pr⟩ := c.partner lt s (.rcmF o)
  have g := g (by omega)
  exact c.tie (n := atFee n f) (n' := atFee n' f) (by simp only [atFee, ev]) pk (g.hd.As.2 _ _ _ ps ps') pr g.cmF
end Cx
end LedgerRules.Criterion.UnseenPacks
