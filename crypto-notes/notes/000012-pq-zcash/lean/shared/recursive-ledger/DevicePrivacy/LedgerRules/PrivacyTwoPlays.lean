import DevicePrivacy.LedgerRules.PlanEventShape
import DevicePrivacy.LedgerRules.SortTxidBlocks
import DevicePrivacy.LedgerRules.SortPackLists
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Two plain plays with one shape, alike before the last answer: versions, notes and keys at equal places match. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
theorem get_map {α β} (f : α → β) {l : List α} {j : Nat} {a} (h : l[j]? = some a) : (l.map f)[j]? = some (f a) := by simp [h]
theorem mapM_at {α} {f : Nat → Option α} : ∀ {vs : List Nat} {ks : List α}, vs.mapM f = some ks → LR (fun v y => f v = some y) vs ks
  | [], _, w => by cases w; exact lr_nil
  | a :: r, _, w => by
    rw [List.mapM_cons] at w
    obtain ⟨b, e1, w⟩ := Option.bind_eq_some_iff.1 w; obtain ⟨t, e2, w⟩ := Option.bind_eq_some_iff.1 w; cases w
    exact lr_cons.2 ⟨e1, mapM_at e2⟩
def Old (p : KP P two R accts roles) (a : Term) : Prop := ∃ k, k + 1 < p.ms.length ∧ a ∈ (ent p k).words ∨ k < p.ms.length ∧ a ∈ (inp p k).words
/-- event k is no block of several stamps -/
def Solo (p : KP P two R accts roles) (k : Nat) : Prop := ∀ b par e vs fs, p.x[k]? = some (.block b par e vs fs true true) → vs.length ≤ 1
theorem solo_pr {α β Q lt lt'} {f : α → Pack Term} {g : β → Pack Term} {ks : List α} {ks' : List β} {y y' l0 l1} (l : ks.length ≤ 1) (a : y ∈ ks) (a' : y' ∈ ks')
    (h : PR Q ((dBlk (srtB l0 P (ks.map f))).wire lt) ((dBlk (srtB l1 P (ks'.map g))).wire lt')) : PR Q ((dPack (f y)).wire lt) ((dPack (g y')).wire lt') := by
  obtain ⟨m0, x0, y0⟩ := unwireL h; obtain ⟨m, x, z⟩ := lr_permL (srtB_perm _) x0
  obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 (((z.trans y0).trans (srtB_perm _)).symm.subset (List.mem_map_of_mem a'))
  obtain ⟨j, e'⟩ := List.mem_iff_getElem?.1 a
  have := (List.getElem?_eq_some_iff.1 e).1; have := (List.getElem?_eq_some_iff.1 e').1; have := x.1; rw [List.length_map] at this
  exact x.2 i _ _ (get_map _ ((show j = i by omega) ▸ e')) e
/-- a version is first shown alone -/
theorem solo_of {p : KP P two R accts roles} (g : inPlain p.x = true) (F : Forms p) (rg : rigid roles p.w.ev = true) {v k1 r f an e} (x : Ver p k1 v r f an e) :
    ∀ k j, PackAt p k j v → ∃ k0 ≤ k, ∃ i, PackAt p k0 i v ∧ Solo p k0 := by
  intro k; induction k using Nat.strongRecOn with | _ k ih => ?_
  intro j h
  refine (Classical.em (Solo p k)).elim (⟨k, Nat.le_refl _, j, h, ·⟩) fun n => ?_
  rcases h with ⟨_, z, _⟩ | ⟨_, _, _, vs, _, z, s⟩
  · exact absurd (fun _ _ _ _ _ y => nomatch z.symm.trans y) n
  have l : ¬ vs.length ≤ 1 := fun l => n fun _ _ _ _ _ y => by cases z.symm.trans y; exact l
  obtain ⟨i, li, y, ej, pe⟩ := rigid_at rg z v (by simp only [argsE, l, ite_false]; exact List.mem_of_getElem? s)
  have no : ¬ Made p i v := fun m => by
    cases F.once _ _ _ m (.inl ⟨_, _, _, _, x⟩); obtain ⟨_, _, x⟩ := x; cases ej.symm.trans x; cases pe
  have up : ∀ j, PackAt p i j v → ∃ k0 ≤ k, ∃ i, PackAt p k0 i v ∧ Solo p k0 := fun j h => let ⟨k0, a, b⟩ := ih i li j h; ⟨k0, by omega, b⟩
  cases y with
  | send => obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 pe; cases beq_iff_eq.1 e1; exact up 0 (.inl ⟨_, ej, e2, rfl⟩)
  | block =>
    simp only [pubMined, Bool.and_eq_true, List.contains_iff_mem] at pe
    obtain ⟨⟨rfl, rfl⟩, e⟩ := pe; obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 e
    exact up i (.inr ⟨_, _, _, _, _, ej, e⟩)
  | offer => cases beq_iff_eq.1 pe; exact absurd (.inr (.inl ⟨_, ej⟩)) no
  | agg => cases beq_iff_eq.1 pe; cases (plain_ev g (List.mem_of_getElem? ej) :); exact absurd (.inr (.inr ⟨_, _, _, _, ej⟩)) no
  | _ => cases pe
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
  rg : rigid roles p.w.ev = true ∧ rigid roles q.w.ev = true
  pb : PubOrd p q (C2 S)
  pb' : PubOrd q p (C2 (flip S))
structure Same (d d' : PD) : Prop where
  num : d.ord.length = d'.ord.length ∧ d.pub = d'.pub ∧ d.len = d'.len ∧ d.ext = d'.ext
  hos : ∀ (i : Nat) y, d.outs[i]? = some y → y.1 = none → ∃ (i' : Nat) (y' : _), d'.outs[i']? = some y' ∧ y'.1 = none ∧ d.hk[i]?.getD 0 = d'.hk[i']?.getD 0 ∧
    y.2.1 = y'.2.1 ∧ d.ord.idxOf (d.ins.length + i) = d'.ord.idxOf (d'.ins.length + i')
  chg : d.chg = none → d'.chg = none ∧ d.hk[d.outs.length]?.getD 0 = d'.hk[d'.outs.length]?.getD 0 ∧ d.cap = d'.cap
variable {p q : KP P two R accts roles} {π S} (c : Cx p q π S)
include c
namespace Cx
theorem symm : Cx q p (flip π) (flip S) := ⟨c.g', c.g, c.F', c.F, c.T', c.T, c.pub', c.pub, c.u.flip,
  fun _ _ _ _ x y => (c.bij _ _ _ _ x y).symm, fun k e e' x y => (c.dm k e' e y x).symm, fun a b s => (c.old b a s).symm, c.rg.symm, c.pb', c.pb⟩
theorem len : p.x.length = q.x.length := by rw [c.F.len.1, c.F'.len.1, c.pub.len]
theorem lt {k e} (h : p.x[k]? = some e) : k < p.ms.length := c.F.len.1 ▸ (List.getElem?_eq_some_iff.1 h).1
theorem ev {k : Nat} {e} (h : p.x[k]? = some e) : ∃ e', q.x[k]? = some e' ∧ EvM π roles p.x q.x e e' :=
  have := List.getElem?_eq_getElem (c.len ▸ (List.getElem?_eq_some_iff.1 h).1 : k < q.x.length); ⟨_, this, evM_of (c.dm k _ _ h this)⟩
theorem packM {k j v} (h : PackAt p k j v) : ∃ v', PackAt q k j v' ∧ DM π (shPack p.x v) (shPack q.x v') ∧
    ∀ y y', p.w.pack? v = some y → q.w.pack? v' = some y' → k + 1 < p.ms.length →
      (Solo p k → PR (C2 S) ((dPack y.pack.1).wire p.lt) ((dPack y'.pack.1).wire q.lt)) ∧ PR (C2 S) (relW (env p) y.rel) (relW (env q) y'.rel) := by
  rcases h with ⟨to, e, s, rfl⟩ | ⟨b, par, ep, vs, fs, e, s⟩ <;> obtain ⟨e', a, m⟩ := c.ev e
  · cases m with
    | quiet x => exact nomatch s.symm.trans x
    | send _ s' _ m =>
      refine ⟨_, .inl ⟨_, a, s', rfl⟩, m, fun y y' u u' l => ?_⟩
      have x := c.F.ent k _ e; have x' := c.F'.ent k _ a; have z := c.pub.ent k l
      simp only [EntIs, s, s', u, u', ite_true] at x x'
      obtain ⟨_, _, x⟩ := x; obtain ⟨_, _, x'⟩ := x'
      rw [x, x'] at z; simp only [dPP, Doc.list, Doc.wire, pr_cons] at z
      exact ⟨fun _ => z.2.2.2.1.1, z.2.2.1⟩
  · cases m with
    | quiet x => exact x.elim
    | mine m =>
      cases (plain_ev c.g' (List.mem_of_getElem? a) :)
      obtain ⟨v', s', m⟩ := (dm_map m).2 j v s
      refine ⟨_, .inr ⟨_, _, _, _, _, a, s'⟩, m, fun y y' u u' l => ?_⟩
      obtain ⟨ks, _, w, _, x⟩ := c.F.ent k _ e; obtain ⟨ks', _, w', _, x'⟩ := c.F'.ent k _ a
      have z := c.pub.ent k l
      have at_ : ∀ {α} {f : Nat → Option α} {vs : List Nat} {ks : List α} {j : Nat} {v y}, vs.mapM f = some ks → vs[j]? = some v → f v = some y → ks[j]? = some y :=
        fun w s u => let ⟨_, a, b⟩ := (mapM_at w).get s; Option.some.inj (b.symm.trans u) ▸ a
      rw [x, x'] at z; simp only [Doc.list, Doc.wire, pr_cons, dl, wire_list] at z
      have a1 := at_ w s u; have a2 := at_ w' s' u'
      exact ⟨fun so => solo_pr (ks := ks) (ks' := ks') (f := (·.pack.1)) (g := (·.pack.1)) ((mapM_at w).1 ▸ so _ _ _ _ _ e) (List.mem_of_getElem? a1) (List.mem_of_getElem? a2) z.2.2.1,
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
def bodyOf (p : KP P two R accts roles) (d : PD) (n : Note Term) (f e : Nat) : Body Term :=
  ⟨d.pl.q.hd, .ofNat e, (wired d.pl).map (pairOf p d.q e), .ofNat f, (atFee n f).cm (symOps p.lt)⟩
/-- pack v, shown in event k, is the version of plan r -/
structure Sh (p : KP P two R accts roles) (k j v k1 r f an e : Nat) (d : PD) (n : Note Term) (y) (ht : Nat) (a : Term) : Prop where
  pk : PackAt p k j v
  ver : Ver p k1 v r f an e
  has : Has p r d
  chg : ChgOf p r n
  pack : p.w.pack? v = some y
  eq : y.pack.1 = [(bodyOf p d n f e, ht, a)] ∧ y.rel = k1 + 1 ∧ okd p y = true ∧ f < 2 ^ 64 ∧ (∀ i ∈ y.oks, i = d.pl.q.hd.m (symOps p.lt) P) ∧
    y.pack.2 = [⟨0, ht, (env p).coin (k1 + 1) 63, [d.pl.q.hd.m (symOps p.lt) P], []⟩]
theorem Sh.out {k j v k1 r f an e d n y ht a h} (s : Sh p k j v k1 r f an e d n y ht a) (l : k < h) : Out p h r f e := ⟨_, _, _, _, _, l, s.pk, s.ver⟩
include c
theorem Cx.verM {k j v k1 r f an e} (h : PackAt p k j v) (x : Ver p k1 v r f an e) : ∃ d n y ht a v' k2 r' d' n' y' a',
    Sh p k j v k1 r f an e d n y ht a ∧ Sh q k j v' k2 r' f an e d' n' y' ht a' ∧ π (3 * r) (3 * r') ∧ Same d d' ∧ Same d' d ∧ C2 S a a' ∧
    (k + 1 < p.ms.length → ER (C2 S) (bodyOf p d n f e, ht, a) (bodyOf q d' n' f e, ht, a') ∧
      C2 S ((env p).memo (2 * (k1 + 1) + 1) 0) ((env q).memo (2 * (k2 + 1) + 1) 0)) := by
  obtain ⟨v', h', m, z⟩ := c.packM h
  obtain ⟨y, _, _, n, nd, u1, u2, u3, u4, u5, u6, u7, u8, u9, ua, ub⟩ := c.F.ver _ _ _ _ _ _ x
  obtain ⟨d, rfl, rfl, hs⟩ := c.F.has u2
  rw [hs.packE c.F x] at m
  rcases pack_or c.g' v' with ⟨k2, r', f', an', e', x'⟩ | w
  · obtain ⟨y', _, _, n', nd', w1, w2, w3, w4, w5, w6, w7, w8, w9, _, wb⟩ := c.F'.ver _ _ _ _ _ _ x'
    obtain ⟨d', rfl, rfl, hs'⟩ := c.F'.has w2
    rw [hs'.packE c.F' x'] at m
    obtain ⟨a, rfl, rfl, s⟩ := c.same hs hs' m
    have b := c.before h x; have b' := c.at_lt h
    obtain ⟨l, g⟩ := c.pub.anc an nd nd' (ua.imp_right fun ⟨j, l, r⟩ => ⟨j, by omega, r⟩) u4 w4
    rw [← l] at w5 w7 wb; cases w7.trans u7.symm
    refine ⟨d, n, y, _, _, v', k2, r', d', n', y', _, ⟨h, x, hs, u3, u1, u5, u6, u9, u8, ub⟩, ⟨h', x', hs', w3, w1, w5, w6, w9, w8, wb⟩, a, s,
      (c.symm.same hs' hs m.symm).2.2.2, g, fun l => ?_⟩
    obtain ⟨k0, l0, _, h0, so⟩ := solo_of c.g c.F c.rg.1 x _ _ h
    obtain ⟨v0, _, m0, z0⟩ := c.packM h0
    obtain rfl : v0 = v' := by
      rw [hs.packE c.F x] at m0
      rcases pack_or c.g' v0 with ⟨_, _, _, _, _, t⟩ | e'
      · obtain ⟨_, _, _, _, _, _, z, _⟩ := c.F'.ver _ _ _ _ _ _ t; obtain ⟨_, _, _, h2⟩ := c.F'.has z
        rw [h2.packE c.F' t] at m0
        exact (t.eq c.F' x' (.inr (by have := (c.bij _ _ _ _ (c.same hs h2 m0).1 a).1 rfl; omega))).2.1
      · rw [e'] at m0; cases m0
    have := And.intro ((z0 y y' u1 w1 (by omega)).1 so) (z y y' u1 w1 l).2
    rw [u5, w5, wire_one, wire_one, u6, w6] at this
    exact ⟨(lr_cons.1 (pr_pack.1 this.1)).1, pr_w.1 this.2⟩
  · rw [w] at m; cases m
theorem Cx.sentM {k v v' y y'} (h : Sent p k v) (h' : PackAt q k 0 v') (u : p.w.pack? v = some y) (u' : q.w.pack? v' = some y') :
    Sent q k v' ∧ (k + 1 < p.ms.length → PR (C2 S) ((dParts y.pack.2).wire p.lt) ((dParts y'.pack.2).wire q.lt)) := by
  obtain ⟨to, e, s⟩ := h; obtain ⟨e', a, m⟩ := c.ev e
  cases m with
  | quiet x => exact nomatch s.symm.trans x
  | send _ s' =>
    rcases h' with ⟨_, b, _⟩ | ⟨_, _, _, _, _, b, _⟩ <;> cases a.symm.trans b
    refine ⟨⟨_, a, s'⟩, fun l => ?_⟩
    have x := c.F.ent k _ e; have x' := c.F'.ent k _ a; have z := c.pub.ent k l
    simp only [EntIs, s, s', u, u', ite_true] at x x'
    obtain ⟨_, _, x⟩ := x; obtain ⟨_, _, x'⟩ := x'
    rw [x, x'] at z; simp only [dPP, Doc.list, Doc.wire, pr_cons] at z
    exact z.2.2.2.1.2
end DevicePrivacy.LedgerRules.Criterion
