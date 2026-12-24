import LedgerRules.WidePlayPacks
import LedgerRules.SlotNaturality
import LedgerRules.PlayKeyMatch
/-! Public packs of two wide plays correspond: versions that were shown, offers, and what strangers make of them. -/
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p q : KP P Hs accts roles} {π} {S : Term → Term → Prop}
theorem inp_at {k m} (h : p.ms[k]? = some m) : inp p k = m.input := by simp [inp, h]
/-- release words of corresponding packs -/
inductive RelR (p q : KP P Hs accts roles) (π : Nat → Nat → Prop) : Nat → Nat → Prop
  | ver {k j v k1 r f an e d n y ht a v' k2 r' d' n' y' a'} : Sh p k j v k1 r f an e d n y ht a → Sh q k j v' k2 r' f an e d' n' y' ht a' →
      π (3 * r) (3 * r') → RelR p q π (k1 + 1) (k2 + 1)
  | off {k v l v' l'} : p.x[k]? = some (.offer v l) → q.x[k]? = some (.offer v' l') → RelR p q π (k + 1) (k + 1)
  | agg {k v t op l v' t' l'} : Agg p k v t op l → Agg q k v' t' op l' → RelR p q π (k + 1) (k + 1)
structure PkR (p q : KP P Hs accts roles) (π S) (y : PackRec (designH P Hs Term (symOps p.lt))) (y' : PackRec (designH P Hs Term (symOps q.lt))) : Prop where
  pack : LR (ER (C2 S)) y.pack y'.pack
  ok : OkR p.lt P (C2 S) y.oks y'.oks
  ok' : OkR q.lt P (C2 (flip S)) y'.oks y.oks
  rel : RelR p q π y.rel y'.rel
theorem okd_iff {y} : okd p y = true ↔ ∀ z ∈ (show Pack Term from y.pack), z.1.coin % 2 = 0 ∨ z.1.m (symOps p.lt) P ∈ y.oks := by
  refine List.all_eq_true.trans (List.forall_mem_map.trans ?_)
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]; rfl
theorem okd_half {y y'} (h : LR (ER (C2 (flip S))) y'.pack y.pack) (o : OkR p.lt P (C2 S) y.oks y'.oks) (a : okd p y = true) : okd q y' = true :=
  okd_iff.2 fun z m => by
    obtain ⟨x, mx, r⟩ := h.mem m
    refine Classical.or_iff_not_imp_left.2 fun od => ?_
    rw [r.hd.num.2.2.2.2] at od
    exact o _ _ od ((okd_iff.1 a x mx).resolve_left od) (r.hd.m (lt := q.lt) (lt' := p.lt)).flip
theorem PkR.okd {y y'} (h : PkR p q π S y y') : okd p y = okd q y' := Bool.eq_iff_iff.2
  ⟨okd_half (h.pack.swap.mono fun _ _ _ _ => ER.c2flip) h.ok, okd_half (S := flip S) h.pack h.ok'⟩
theorem WidePacks.oksIn {lt lt' S a b} {k k' : Pack Term} (h : OkR lt P (C2 S) a b) (g : ∀ y ∈ k, ∀ z, C2 S (y.1.m (symOps lt) P) z → ∃ y' ∈ k', y'.1.m (symOps lt') P = z) :
    OkR lt P (C2 S) (oksIn (c := designH P Hs Term (symOps lt)) k a) (oksIn (c := designH P Hs Term (symOps lt')) k' b) := fun x z od m r => by
  obtain ⟨m, t⟩ := List.mem_filter.1 m; obtain ⟨_, t0, e⟩ := List.any_eq_true.1 t; obtain ⟨y, t1, rfl⟩ := List.mem_map.1 t0
  obtain ⟨y', t', e'⟩ := g y t1 z ((beq_iff_eq.1 e : y.1.m (symOps lt) P = _) ▸ r)
  exact List.mem_filter.2 ⟨h x z od m r, List.any_eq_true.2 ⟨_, List.mem_map_of_mem t', beq_iff_eq.2 e'⟩⟩
variable (c : Cx p q π S)
include c
namespace Cx
theorem okV {k j v k1 r f an e d n y ht a v' k2 r' d' n' y' a'} (s : Sh p k j v k1 r f an e d n y ht a) (s' : Sh q k j v' k2 r' f an e d' n' y' ht a')
    (g : ER (C2 S) (bodyOf p d n f e, ht, a) (bodyOf q d' n' f e, ht, a')) : OkR p.lt P (C2 S) y.oks y'.oks := fun h z od m w => by
  have e := s.eq.2.2.2.2 _ m
  rw [c.pb.minj _ _ e, show d.pl.q.hd.coin = _ from g.hd.num.2.2.2.2] at od
  rw [(c.u _ _ _ _ w (g.hd.m (lt := p.lt) (lt' := q.lt) (P := P))).1 e]
  exact (okd_iff.1 s'.eq.2.2.1 _ (s'.eq.1 ▸ .head _)).resolve_left od
theorem notVer {k v} (m : Made p k v) (n : ∀ r f an e, ¬ Ver p k v r f an e) : shPack p.x v = .w (3 * v + 2) :=
  (pack_or c.g v).resolve_left fun ⟨_, _, _, _, _, x⟩ => n _ _ _ _ (c.F.once _ _ _ (.inl ⟨_, _, _, _, x⟩) m ▸ x)
theorem nameM {v v' v2} (e : shPack p.x v = .w (3 * v + 2)) (m : DM π (shPack p.x v) (shPack q.x v')) (w : π (3 * v + 2) (3 * v2 + 2)) : v' = v2 := by
  rcases pack_or c.g' v' with ⟨_, _, _, _, _, t⟩ | e'
  · obtain ⟨_, _, _, _, _, _, s, _⟩ := c.F'.ver _ _ _ _ _ _ t; obtain ⟨_, _, _, hs⟩ := c.F'.has s
    rw [e, hs.packE c.F' t] at m; cases m
  · rw [e, e'] at m; have := (c.bij _ _ _ _ (dm_w.1 m) w).1 rfl; omega
theorem pubR : ∀ k v v' y, Made p k v → p.w.pack? v = some y → DM π (shPack p.x v) (shPack q.x v') →
    (∀ r f an e, Ver p k v r f an e → ∃ j i, j + 1 < p.ms.length ∧ PackAt p j i v) → ∃ y', q.w.pack? v' = some y' ∧ PkR p q π S y y' := by
  intro k; induction k using Nat.strongRecOn with | _ k ih => ?_
  intro v v' y md u m pb
  rcases id md with ⟨_, _, _, _, x⟩ | ⟨_, x⟩ | ⟨tip, op, args, x⟩
  · obtain ⟨j, i, l, h⟩ := pb _ _ _ _ x
    obtain ⟨d, n, _, _, _, v2, _, r', d', n', y', _, s, s', w, _, _, _, g⟩ := c.verM h x
    cases u.symm.trans s.pack
    obtain rfl : v' = v2 := by
      rw [s.has.packE c.F x] at m
      rcases pack_or c.g' v' with ⟨_, _, _, _, _, t⟩ | e'
      · obtain ⟨_, _, _, _, _, _, z, _⟩ := c.F'.ver _ _ _ _ _ _ t; obtain ⟨_, _, _, hs⟩ := c.F'.has z
        rw [hs.packE c.F' t] at m
        exact (t.eq c.F' s'.ver (.inr (by have := (c.bij _ _ _ _ (c.same s.has hs m).1 w).1 rfl; omega))).2.1
      · rw [e'] at m; cases m
    refine ⟨y', s'.pack, ?_, c.okV s s' (g l).1, c.symm.okV s' s (g l).1.c2flip, ?_⟩
    · rw [s.eq.1, s'.eq.1]; exact lr_cons.2 ⟨(g l).1, lr_nil⟩
    · rw [s.eq.2.1, s'.eq.2.1]; exact .ver s s' w
  · obtain ⟨_, z, ev⟩ := c.ev x
    cases ev with
    | quiet x => exact x.elim
    | offer w =>
      cases c.nameM (c.notVer md fun _ _ _ _ ⟨_, _, t⟩ => nomatch t.symm.trans x) m w
      obtain ⟨_, _, a1, a2, a3, _⟩ := c.F.ent _ _ x; obtain ⟨y', _, b1, b2, b3, _⟩ := c.F'.ent _ _ z
      cases u.symm.trans a1
      have i := c.pub.inp k
      rw [inp_at a2, inp_at b2] at i
      exact ⟨y', b1, pr_pack.1 (pr_cons.1 (pr_cons.1 i).2).1, c.pb.oks _ _ _ _ _ _ _ x z u b1, c.pb'.oks _ _ _ _ _ _ _ z x b1 u, by rw [a3, b3]; exact .off x z⟩
  · obtain ⟨_, x0⟩ := id x
    obtain ⟨_, z, ev⟩ := c.ev x0
    cases ev with
    | quiet x => exact x.elim
    | @agg _ _ _ _ _ _ _ _ tip' args' _ w et dm =>
      cases (plain_ev c.g' (List.mem_of_getElem? z) :)
      cases c.nameM (c.notVer md fun _ _ _ _ ⟨_, _, t⟩ => nomatch t.symm.trans x0) m w
      have x' : Agg q k v' tip' op args' := ⟨_, z⟩
      obtain ⟨_, ks, nd, l, st, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := c.F.agg _ _ _ _ _ x
      obtain ⟨y', ks', nd', l', st', b1, b2, b3, _, _, b6, b7, b8, b9⟩ := c.F'.agg _ _ _ _ _ x'
      cases u.symm.trans a1
      have lk := c.lt x0
      have A := mapM_at a2; have B := mapM_at b2
      have g : LR (PkR p q π S) ks ks' := by
        refine ⟨by rw [← A.1, ← B.1, (dm_map dm).1], fun i t t' s s' => ?_⟩
        obtain ⟨a, ea, pa⟩ := A.swap.get s
        obtain ⟨a', ea', d⟩ := (dm_map dm).2 i a ea
        obtain ⟨k', lt, mk⟩ := a5 a (List.mem_of_getElem? ea)
        obtain ⟨_, pa', r⟩ := ih k' lt a a' t mk pa d fun _ _ _ _ vr => by
          obtain ⟨j, lj, f, ej, pe⟩ := rigid_at c.rg.1 x0 a (List.mem_of_getElem? ea)
          have no : Made p j a → ∃ a b d e g h i k, f = .prove a b d e g h i k := fun z => by
            cases c.F.once _ _ _ z mk; obtain ⟨_, _, vr⟩ := vr; exact ⟨_, _, _, _, _, _, _, _, Option.some.inj (ej.symm.trans vr)⟩
          cases f with
          | send =>
            obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 pe; cases beq_iff_eq.1 e1
            exact ⟨j, 0, by omega, .inl ⟨_, ej, e2, rfl⟩⟩
          | block =>
            simp only [pubE, Bool.and_eq_true, List.contains_iff_mem] at pe
            obtain ⟨⟨rfl, rfl⟩, e⟩ := pe; obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 e
            exact ⟨j, i, by omega, .inr ⟨_, _, _, _, _, ej, e⟩⟩
          | offer => cases beq_iff_eq.1 pe; obtain ⟨_, _, _, _, _, _, _, _, e⟩ := no (.inr (.inl ⟨_, ej⟩)); cases e
          | agg =>
            cases beq_iff_eq.1 pe; cases (plain_ev c.g (List.mem_of_getElem? ej) :)
            obtain ⟨_, _, _, _, _, _, _, _, e⟩ := no (.inr (.inr ⟨_, _, _, _, ej⟩)); cases e
          | _ => cases pe
        cases pa'.symm.trans (B.2 i a' t' ea' s'); exact r
      have pk : LR (ER (C2 S)) y.pack y'.pack := by
        rw [a7, b7]
        refine sort_lr p.ord q.ord c.pb.ord (agg_lr c.u (g.map fun _ _ r => r.pack) (fun d e => ?_) a6 b6)
        cases et d e
        exact c.pb.lift _ _ _ (a4.imp_right fun ⟨j, l, r⟩ => ⟨j, by omega, r⟩) a3 b3
      refine ⟨y', b1, pk, a8 ▸ b8 ▸ (OkR.flat ((g.src _).mono fun _ _ _ _ r => r.ok)).oksIn (two := false) (R := 0) (lr_ids c.u pk),
        a8 ▸ b8 ▸ (OkR.flat ((g.src _).swap.mono fun _ _ _ _ r => r.ok')).oksIn (two := false) (R := 0) (lr_ids c.u.flip (pr_pack.1 ((pr_pack.2 pk).flip.mono fun _ _ _ _ => Cl.flip))), ?_⟩
      rw [a9, b9]
      rcases g.find (f := fun x => dPack x.pack == dPack y.pack) (g := fun x => dPack x.pack == dPack y'.pack) fun t t' r => Bool.eq_iff_iff.2 (by
        rw [beq_iff_eq, beq_iff_eq]; exact pr_eq c.u (pr_pack.2 r.pack) (pr_pack.2 pk)) with ⟨e, e'⟩ | ⟨_, _, e, e', r⟩ <;> rw [e, e']
      · exact .agg x x'
      · exact r.rel
/-- a shown pack that is no version -/
theorem showR {k j v y k'} (h : PackAt p k j v) (u : p.w.pack? v = some y) (md : Made p k' v) (n : ∀ r f an e, ¬ Ver p k' v r f an e) :
    ∃ v' y', PackAt q k j v' ∧ q.w.pack? v' = some y' ∧ PkR p q π S y y' ∧
      (k + 1 < p.ms.length → PR (C2 S) (relW (env p) y.rel) (relW (env q) y'.rel)) :=
  let ⟨v', h', m, z⟩ := c.packM h; let ⟨y', u', r⟩ := c.pubR k' v v' y md u m fun _ _ _ _ x => (n _ _ _ _ x).elim
  ⟨v', y', h', u', r, fun l => (z y y' u u' l).2⟩
end Cx
end LedgerRules.Criterion.PlanWorlds
