import LedgerRules.AlignedTwinPlays
/-! Packs of two aligned plays correspond as sets. -/
namespace LedgerRules.Criterion.UnseenPacks
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles} {π : Nat → Nat → Prop} {S : Term → Term → Prop}
def LP {α β : Type} (Q : α → β → Prop) (l : List α) (l' : List β) : Prop := ∃ m, LR Q l m ∧ m.Perm l'
namespace LP
variable {α β : Type} {Q : α → β → Prop} {l l'}
theorem mono {Q'} (h : LP Q l l') (m : ∀ a b, Q a b → Q' a b) : LP Q' l l' := h.imp fun _ => .imp_left (·.mono fun a _ b _ => m a b)
theorem mono' {Q'} (h : LP Q l l') (m : ∀ a ∈ l, ∀ b ∈ l', Q a b → Q' a b) : LP Q' l l' := h.imp fun _ ⟨u, v⟩ => ⟨u.mono fun a i b j => m a i b (v.subset j), v⟩
theorem perm {a b} (h : LP Q l l') (x : l.Perm a) (y : l'.Perm b) : LP Q a b :=
  let ⟨_, u, v⟩ := h; let ⟨m, u', v'⟩ := lr_permL x u; ⟨m, u', (v'.trans v).trans y⟩
theorem swap (h : LP Q l l') : LP (flip Q) l' l := let ⟨_, u, v⟩ := h; lr_permL v u.swap
theorem mem (h : LP Q l l') {a} (m : a ∈ l) : ∃ b ∈ l', Q a b := let ⟨_, u, v⟩ := h; let ⟨b, x, y⟩ := u.mem m; ⟨b, v.subset x, y⟩
theorem flat {l l'} (h : LR (LP Q) l l') : LP Q l.flatten l'.flatten :=
  h.ind (M := fun l l' => LP Q l.flatten l'.flatten) ⟨_, lr_nil, .nil⟩ fun _ _ _ _ ⟨_, a, b⟩ _ ⟨_, c, d⟩ => ⟨_, a.app c, b.append d⟩
theorem dp {Q l l'} (h : LP (ER Q) l l') : DP Q (dPack l) (dPack l') :=
  let ⟨_, u, v⟩ := h; .set (dp_dl (u.mono fun _ _ _ _ e => (pr_ent.2 e).dp (flat_dEnt _))) (v.map _)
end LP
theorem pr_tt {a a' : Doc Term} (x : PR (C2 S) a a') : ∀ {b'}, PR (TT S) a b' → a' = b' := by
  induction x with
  | w r => intro _ y; cases y with | w s => rw [(s _ _ r).1 rfl]
  | n | nil => intro _ y; cases y; rfl
  | cons _ _ i j => intro _ y; cases y with | cons s t => rw [i s, j t]
  | set _ i => intro _ y; cases y with | set s => rw [i s]
variable (p q π S)
/-- bodies of versions that the leak matches -/
def VN (b b' : Body Term) : Prop := ∃ k j v k1 r f an e d n y ht a k' j' v' k2 r' d' n' y' a', Sh p k j v k1 r f an e d n y ht a ∧
  Sh q k' j' v' k2 r' f an e d' n' y' ht a' ∧ π (3 * r) (3 * r') ∧ Same d d' ∧ Same d' d ∧ b = bodyOf p d n f e ∧ b' = bodyOf q d' n' f e
structure EN (o o' : List Term) (z z' : Body Term × Nat × Term) : Prop where
  tt : PR (TT S) (dBody z.1) (dBody z'.1)
  anc : z.2.1 = z'.2.1 ∧ C2 S z.2.2 z'.2.2
  src : PR (C2 S) (dBody z.1) (dBody z'.1) ∨ VN p q π z.1 z'.1 ∧ (z.1.coin % 2 = 0 ∨ z.1.m (symOps p.lt) P ∈ o) ∧ (z'.1.coin % 2 = 0 ∨ z'.1.m (symOps q.lt) P ∈ o')
inductive RelR : Nat → Nat → Prop
  | ver {k j v k1 r f an e k' j' v' k2 r' f' an' e'} : SeenR p k j v → Ver p k1 v r f an e → SeenR q k' j' v' → Ver q k2 v' r' f' an' e' →
      π (3 * r) (3 * r') → RelR (k1 + 1) (k2 + 1)
  | off {k v l v' l'} : p.x[k]? = some (.offer v l) → q.x[k]? = some (.offer v' l') → RelR (k + 1) (k + 1)
  | agg {k v t op l v' t' l'} : Agg p k v t op l → Agg q k v' t' op l' → RelR (k + 1) (k + 1)
structure PkN (y : PackRec (design P two R Term (symOps p.lt))) (y' : PackRec (design P two R Term (symOps q.lt))) : Prop where
  pack : LP (EN p q π S y.oks y'.oks) y.pack y'.pack
  srt : KSrt p.lt P y.pack ↔ KSrt q.lt P y'.pack
  ok : OkR p.lt P (C2 S) y.oks y'.oks
  ok' : OkR q.lt P (C2 (flip S)) y'.oks y.oks
  rel : RelR p q π y.rel y'.rel
variable {p q π S}
theorem EN.flip {o o' z z'} (h : EN p q π S o o' z z') : EN q p (flip π) (flip S) o' o z' z :=
  ⟨h.tt.flip.mono fun _ _ _ _ => TT.flip, ⟨h.anc.1.symm, h.anc.2.flip⟩, h.src.imp (·.flip.mono fun _ _ _ _ => Cl.flip)
    fun ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s, s', w, a, b, c, d⟩, x, y⟩ =>
      ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s', s, w, b, a, d, c⟩, y, x⟩⟩
theorem EN.up {o o' u u' z z'} (h : EN p q π S o o' z z') (a : o ⊆ u) (b : o' ⊆ u') : EN p q π S u u' z z' :=
  ⟨h.tt, h.anc, h.src.imp_right (.imp_right (.imp (.imp_right (a ·)) (.imp_right (b ·))))⟩
theorem EN.in {o o' z z'} {k k' : Pack Term} (h : EN p q π S o o' z z') (a : z ∈ k) (b : z' ∈ k') :
    EN p q π S (oksIn (c := design P two R Term (symOps p.lt)) k o) (oksIn (c := design P two R Term (symOps q.lt)) k' o') z z' :=
  ⟨h.tt, h.anc, h.src.imp_right (.imp_right (.imp (.imp_right fun m => List.mem_filter.2 ⟨m, List.any_eq_true.2 ⟨_, List.mem_map_of_mem a, beq_self_eq_true _⟩⟩)
    (.imp_right fun m => List.mem_filter.2 ⟨m, List.any_eq_true.2 ⟨_, List.mem_map_of_mem b, beq_self_eq_true _⟩⟩)))⟩
theorem body_er {Q b b'} (h : PR Q (dBody b) (dBody b')) (z : Q (.num 0) (.num 0)) : ER Q (b, 0, .num 0) (b', 0, .num 0) :=
  pr_ent.1 (.cons h (.cons (.n _) (.cons (.w z) .nil)))
theorem okd_half {y y'} (h : LP (EN p q π S y.oks y'.oks) y.pack y'.pack) (o : OkR p.lt P (C2 S) y.oks y'.oks) (a : okd p y = true) : okd q y' = true :=
  okd_iff.2 fun z m => by
    obtain ⟨x, mx, r⟩ := h.swap.mem m
    refine (EN.src r).elim (fun r => Classical.or_iff_not_imp_left.2 fun od => ?_) (·.2.2)
    have r := (body_er r (.num 0)).hd
    rw [← show x.1.coin = z.1.coin from r.num.2.2.2.2] at od
    exact o _ _ od ((okd_iff.1 a x mx).resolve_left od) (r.m (lt := p.lt) (lt' := q.lt))
theorem PkN.okd {y y'} (h : PkN p q π S y y') : okd p y = okd q y' := Bool.eq_iff_iff.2
  ⟨okd_half h.pack h.ok, okd_half (h.pack.swap.mono fun _ _ => EN.flip) h.ok'⟩
variable (c : Cx p q π S)
include c
namespace Cx
theorem relV {k j v k1 r f an e h} (s : SeenR p k j v) (x : Ver p k1 v r f an e) (l : h = p.ms.length + 1) : PV p h (.relV r) ((env p).memo (2 * (k1 + 1) + 1) 0) :=
  ⟨_, .relV x, ⟨_, rfl, .inl ⟨k, l ▸ Nat.lt_succ_of_le (c.seen_le s), _, _, _, _, _, _, s, x⟩⟩, .rel _⟩
theorem body_half {o o' u u' z z' w w'} (x : EN p q π S o o' z z') (y : EN p q π S u u' w w') (e : z.1 = w.1) : z'.1 = w'.1 := by
  rcases x.src with a | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s, s', g, _, _, e1, e2⟩, _⟩
  · exact (Laws.body ..).1 (pr_tt a (e ▸ y.tt))
  rcases y.src with a | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t, t', g', _, _, e3, e4⟩, _⟩
  · exact (Laws.body ..).1 (pr_tt a (e ▸ x.tt)).symm
  cases (s.cmF (c.hp s)).inj c.F c.T (congrArg Body.cmF (e3.symm.trans (e.symm.trans e1)) ▸ t.cmF (c.hp t))
  cases plan_fn c.bij g g'
  obtain ⟨_, rfl, _⟩ := s'.ver.eq c.F' t'.ver (.inr rfl)
  cases s'.pack.symm.trans t'.pack
  exact e2.trans ((congrArg Prod.fst (List.cons.inj (s'.eq.1.symm.trans t'.eq.1)).1).trans e4.symm)
theorem body_iff {o o' u u' z z' w w'} (x : EN p q π S o o' z z') (y : EN p q π S u u' w w') : z.1 = w.1 ↔ z'.1 = w'.1 :=
  ⟨c.body_half x y, c.symm.body_half x.flip y.flip⟩
theorem pack_half {o o' u u'} {k a b : Pack Term} (x : LP (EN p q π S o o') k a) (y : LP (EN p q π S u u') k b) : a.Perm b := by
  obtain ⟨m, x, s⟩ := x; obtain ⟨m', y, t⟩ := y
  obtain rfl : m = m' := List.ext_getElem (x.1.symm.trans y.1) fun i l l' => by
    have g := List.getElem?_eq_getElem (x.1 ▸ l : i < k.length)
    have a := x.2 i _ _ g (List.getElem?_eq_getElem l); have b := y.2 i _ _ g (List.getElem?_eq_getElem l')
    exact Prod.ext (c.body_half a b rfl) (Prod.ext (a.anc.1.symm.trans b.anc.1) ((c.u _ _ _ _ a.anc.2 b.anc.2).1 rfl))
  exact s.symm.trans t
theorem agg_lp {o o' X} {A A' : Arch Term X} {op ks ks' l st l' st'} (h : LR (LP (EN p q π S o o')) (if op == .merge then ks else ks.take 1) (if op == .merge then ks' else ks'.take 1))
    (h0 : LR (LP fun z z' => ∃ u u', EN p q π S u u' z z') ks ks')
    (a : ∀ d, op = .lift d → A.views.length = A'.views.length ∧ ∀ (j : Nat) a a', A.ancs[j]? = some a → A'.ancs[j]? = some a' →
      C2 S (a.word (symOps p.lt) P) (a'.word (symOps q.lt) P))
    (e : agg (symOps p.lt) P A op ks = some (l, st)) (e' : agg (symOps q.lt) P A' op ks' = some (l', st')) : LP (EN p q π S o o') l l' := by
  cases op with
  | merge => simp only [agg] at e e'; split at e <;> cases e; split at e' <;> cases e'; exact .flat h
  | cut =>
    rcases ks with _ | ⟨k, r⟩; · cases e
    rcases ks' with _ | ⟨k', r'⟩; · cases e'
    cases e; cases e'
    obtain ⟨m, u, v⟩ := (lr_cons.1 h).1; obtain ⟨m', u', v'⟩ := LP.flat (lr_cons.1 h0).2
    refine ⟨_, u.filter fun y y' s => congrArg _ ((u'.any fun z z' t => Bool.eq_iff_iff.2 ?_).trans v'.any_eq), v.filter _⟩
    rw [beq_iff_eq, beq_iff_eq]; exact let ⟨_, _, t⟩ := t; c.body_iff t s
  | lift d =>
    rcases ks with _ | ⟨k, _ | _⟩ <;> try cases e
    rcases ks' with _ | ⟨k', _ | _⟩ <;> try cases e'
    obtain ⟨x, s, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; cases e
    obtain ⟨x', s', e⟩ := Option.bind_eq_some_iff.1 e'; obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; cases e
    obtain ⟨n, w⟩ := a d rfl
    obtain ⟨m, u, v⟩ := (lr_cons.1 h).1
    refine ⟨_, ?_, v.map _⟩
    exact u.map fun y y' t => ⟨t.tt, ⟨by rw [n], w _ _ _ s (n ▸ s')⟩, t.src⟩
theorem okV {k j v k1 r f an e d n y ht a k' j' v' k2 r' d' n' y' a'} (s : Sh p k j v k1 r f an e d n y ht a) (s' : Sh q k' j' v' k2 r' f an e d' n' y' ht a')
    (w0 : π (3 * r) (3 * r')) : OkR p.lt P (C2 S) y.oks y'.oks := fun h z od m w => by
  have e := s.eq.2.2.2.2 _ m
  obtain ⟨_, _, _, _, _, _, _, l, u, x⟩ := c.T.txid _ _ _ _ s.has.shut (by rw [← e]; exact c.der w)
  obtain ⟨d2, _, _, _, _, _, _, _, d2', _, _, _, _, _, t, t', w', _, _, _, g⟩ := c.verM u x
  cases plan_fn c.bij w0 w'
  have g : HR (C2 S) d2.pl.q.hd d2'.pl.q.hd := (g (by omega)).hd
  rw [(t.has.shut.eq s.has.shut).2, (t'.has.shut.eq s'.has.shut).2] at g
  rw [c.pb.minj _ _ e, g.num.2.2.2.2] at od
  rw [(c.u _ _ _ _ w (g.m (lt := p.lt) (lt' := q.lt) (P := P))).1 e]
  have o' := okd_iff.1 s'.eq.2.2.1 _ (by erw [s'.eq.1]; exact .head _)
  exact o'.resolve_left od
theorem lp_ids {o o'} {k k' : Pack Term} (h : LP (EN p q π S o o') k k') : ∀ y ∈ k, ∀ z, C2 S (y.1.m (symOps p.lt) P) z → ∃ y' ∈ k', y'.1.m (symOps q.lt) P = z := fun y m z w => by
  obtain ⟨y', m', r⟩ := h.mem m
  refine ⟨y', m', ?_⟩
  rcases r.src with a | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s, s', w0, _, _, e1, e2⟩, _⟩
  · exact (c.u _ _ _ _ ((body_er a (.num 0)).hd.m (lt := p.lt) (lt' := q.lt)) w).1 rfl
  rw [e1] at w; rw [e2]
  obtain ⟨_, _, _, _, _, _, _, l, u, x⟩ := c.T.txid _ _ _ _ s.has.shut (c.der w)
  obtain ⟨d2, _, _, _, _, _, _, _, d2', _, _, _, _, _, t, t', w', _, _, _, g⟩ := c.verM u x
  cases plan_fn c.bij w0 w'
  have g : HR (C2 S) d2.pl.q.hd d2'.pl.q.hd := (g (by omega)).hd
  rw [(t.has.shut.eq s.has.shut).2, (t'.has.shut.eq s'.has.shut).2] at g
  exact (c.u _ _ _ _ (g.m (lt := p.lt) (lt' := q.lt) (P := P)) w).1 rfl
theorem notVer {k v} (m : Made p k v) (n : ∀ r f an e, ¬ Ver p k v r f an e) : shPack p.x v = .w (3 * v + 2) :=
  (pack_or c.g v).resolve_left fun ⟨_, _, _, _, _, x⟩ => n _ _ _ _ (c.F.once _ _ _ (.inl ⟨_, _, _, _, x⟩) m ▸ x)
theorem nameM {v v' v2} (e : shPack p.x v = .w (3 * v + 2)) (m : DM π (shPack p.x v) (shPack q.x v')) (w : π (3 * v + 2) (3 * v2 + 2)) : v' = v2 := by
  rcases pack_or c.g' v' with ⟨_, _, _, _, _, t⟩ | e'
  · obtain ⟨_, _, _, _, _, _, s, _⟩ := c.F'.ver _ _ _ _ _ _ t; obtain ⟨_, _, _, hs⟩ := c.F'.has s
    rw [e, hs.packE c.F' t] at m; cases m
  · rw [e, e'] at m; have := (c.bij _ _ _ _ (dm_w.1 m) w).1 rfl; omega
theorem pubR : ∀ k, k + 1 < p.ms.length → ∀ v v' y, Made p k v → p.w.pack? v = some y → DM π (shPack p.x v) (shPack q.x v') →
    (∀ r f an e, Ver p k v r f an e → ∃ j, j + 1 < p.ms.length ∧ Arg p j v) → ∃ y', q.w.pack? v' = some y' ∧ PkN p q π S y y' := by
  intro k; induction k using Nat.strongRecOn with | _ k ih => ?_
  intro lk0 v v' y md u m pb
  rcases id md with ⟨_, _, _, _, x⟩ | ⟨_, x⟩ | ⟨tip, op, args, x⟩
  · obtain ⟨j, l, h⟩ := pb _ _ _ _ x
    obtain ⟨v2, h', m2, lt, z⟩ := c.argM h
    have vi : ∀ {Q}, Via p Q p.ms.length 0 v := .inr ⟨⟨j, lt, h⟩, .inl rfl⟩
    have vi' : ∀ {Q}, Via q Q q.ms.length 0 v2 := .inr ⟨⟨j, c.pub.len ▸ lt, h'⟩, .inl rfl⟩
    obtain ⟨d, n, _, _, _, _, r', d', n', y', _, s, s', w, sm, sm', g⟩ := c.core vi x vi' m2 lk0
    cases u.symm.trans s.pack
    obtain rfl : v' = v2 := by
      rw [s.has.packE c.F x] at m
      rcases pack_or c.g' v' with ⟨_, _, _, _, _, t⟩ | e'
      · obtain ⟨_, _, _, _, _, _, z, _⟩ := c.F'.ver _ _ _ _ _ _ t; obtain ⟨_, _, _, hs⟩ := c.F'.has z
        rw [hs.packE c.F' t] at m
        exact (t.eq c.F' s'.ver (.inr (by have := (c.bij _ _ _ _ (c.same s.has hs m).1 w).1 rfl; omega))).2.1
      · rw [e'] at m; cases m
    have o := okd_iff.1 s.eq.2.2.1 _ (by erw [s.eq.1]; exact .head _); have o' := okd_iff.1 s'.eq.2.2.1 _ (by erw [s'.eq.1]; exact .head _)
    refine ⟨y', s'.pack, ⟨_, ?_, .refl _⟩, ?_, c.okV s s' w, c.symm.okV s' s w, ?_⟩
    · rw [s.eq.1, s'.eq.1]
      exact lr_cons.2 ⟨⟨c.tt s s' w sm (z l (AlignedPlays.proved x) (AlignedPlays.proved s'.ver)), ⟨rfl, g⟩,
        .inr ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s, s', w, sm, sm', rfl, rfl⟩, o, o'⟩⟩, lr_nil⟩
    · rw [s.eq.1, s'.eq.1]; exact iff_of_true (List.pairwise_singleton ..) (List.pairwise_singleton ..)
    · rw [s.eq.2.1, s'.eq.2.1]; exact .ver vi x vi' s'.ver w
  · obtain ⟨_, z, ev⟩ := c.ev x
    cases ev with
    | quiet x => exact x.elim
    | offer w =>
      cases c.nameM (c.notVer md fun _ _ _ _ ⟨_, _, t⟩ => nomatch t.symm.trans x) m w
      obtain ⟨_, _, a1, a2, a3, _⟩ := c.F.ent _ _ x; obtain ⟨y', _, b1, b2, b3, _⟩ := c.F'.ent _ _ z
      cases u.symm.trans a1
      have i := c.pub.inp k
      rw [inp_at a2, inp_at b2] at i
      have g := pr_pack.1 (pr_cons.1 (pr_cons.1 i).2).1
      exact ⟨y', b1, ⟨_, g.mono fun _ _ _ _ e => have b := (pr_cons.1 (pr_ent.2 e)).1
          ⟨b.mono fun _ _ _ _ r _ _ t => c.u _ _ _ _ t r, ⟨e.num.2.2, e.anc⟩, .inl b⟩, .refl _⟩,
        ⟨KSrt.lr c.pb.ord g, KSrt.lr c.pb'.ord (g.swap.mono fun _ _ _ _ => ER.c2flip)⟩,
        c.pb.oks _ _ _ _ _ _ _ x z u b1, c.pb'.oks _ _ _ _ _ _ _ z x b1 u, by rw [a3, b3]; exact .off x z⟩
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
      have g : LR (PkN p q π S) ks ks' := by
        refine ⟨by rw [← A.1, ← B.1, (dm_map dm).1], fun i t t' s s' => ?_⟩
        obtain ⟨a, ea, pa⟩ := A.swap.get s
        obtain ⟨a', ea', d⟩ := (dm_map dm).2 i a ea
        obtain ⟨k', lt, mk⟩ := a5 a (List.mem_of_getElem? ea)
        obtain ⟨_, pa', r⟩ := ih k' lt (by omega) a a' t mk pa d fun _ _ _ _ _ => ⟨k, lk0, _, _, _, _, x, List.mem_of_getElem? ea⟩
        cases pa'.symm.trans (B.2 i a' t' ea' s'); exact r
      have pk : LP (EN p q π S y.oks y'.oks) y.pack y'.pack := by
        rw [a8, b8]; refine LP.mono' ?_ fun _ i _ j e => EN.in e i j
        rw [a7, b7]
        refine (c.agg_lp (by
          erw [← List.map_take, ← List.map_take, ← apply_ite (List.map _), ← apply_ite (List.map _)]
          exact ((g.src _).mono (Q' := fun t t' => LP (EN p q π S _ _) t.pack t'.pack) fun t m t' m' r => r.pack.mono fun _ _ e => e.up
            (fun _ i => List.mem_flatMap.2 ⟨t, m, i⟩) fun _ i => List.mem_flatMap.2 ⟨t', m', i⟩).map fun _ _ r => r)
          (g.map fun _ _ r => r.pack.mono fun _ _ e => ⟨_, _, e⟩) (fun d e => ?_) a6 b6).perm
          (List.mergeSort_perm _ _).symm (List.mergeSort_perm _ _).symm
        cases et d e
        exact c.pb.lift _ _ _ (a4.imp_right fun ⟨j, l, r⟩ => ⟨j, by omega, r⟩) a3 b3
      have sy : KSrt p.lt P y.pack := a7 ▸ ksrt_sort p.ord _
      have sy' : KSrt q.lt P y'.pack := b7 ▸ ksrt_sort q.ord _
      refine ⟨y', b1, pk, iff_of_true sy sy', a8 ▸ b8 ▸ (OkR.flat ((g.src _).mono fun _ _ _ _ r => r.ok)).oksIn (c.lp_ids pk),
        a8 ▸ b8 ▸ (OkR.flat ((g.src _).swap.mono fun _ _ _ _ r => r.ok')).oksIn (c.symm.lp_ids (pk.swap.mono fun _ _ => EN.flip)), ?_⟩
      rw [a9, b9]
      rcases g.find (f := fun x => dPack x.pack == dPack y.pack) (g := fun x => dPack x.pack == dPack y'.pack) fun t t' r => Bool.eq_iff_iff.2 (by
        rw [beq_iff_eq, beq_iff_eq]; erw [Laws.pack, Laws.pack]
        exact ⟨fun e => (r.srt.1 (e ▸ sy)).eq q.ord sy' (c.pack_half r.pack (e ▸ pk)), fun e => (r.srt.2 (e ▸ sy')).eq p.ord sy
          (c.symm.pack_half (r.pack.swap.mono fun _ _ => EN.flip) (e ▸ pk.swap.mono fun _ _ => EN.flip))⟩) with ⟨e, e'⟩ | ⟨_, _, e, e', r⟩ <;> rw [e, e']
      · exact .agg x x'
      · exact r.rel
/-- the release words of packs shown at one place -/
theorem relS {k j v y} (h : PackAt p k j v) (u : p.w.pack? v = some y) : ∃ v' y', PackAt q k j v' ∧ q.w.pack? v' = some y' ∧ RelR p q π y.rel y'.rel ∧
      (k + 1 < p.ms.length → PR (C2 S) (relW (env p) y.rel) (relW (env q) y'.rel)) := by
  obtain ⟨v', h', m, z⟩ := c.packM h
  obtain ⟨k', lt, md⟩ := c.F.pack k j v y h u
  have l := c.at_lt h
  suffices ∃ y', q.w.pack? v' = some y' ∧ RelR p q π y.rel y'.rel from let ⟨y', u', r⟩ := this; ⟨v', y', h', u', r, fun l => (z y y' u u' l).2⟩
  by_cases x : ∃ r f an e, Ver p k' v r f an e
  · obtain ⟨_, _, _, _, x⟩ := x
    obtain ⟨d, n, _, _, _, _, _, _, _, y', _, s, s', w, _⟩ := c.core (.inl h) x (.inl h') m (by omega)
    cases u.symm.trans s.pack
    exact ⟨y', s'.pack, by rw [s.eq.2.1, s'.eq.2.1]; exact .ver (.inl h) x (.inl h') s'.ver w⟩
  · exact (c.pubR k' (by omega) v v' y md u m fun _ _ _ _ z => (x ⟨_, _, _, _, z⟩).elim).imp fun _ => .imp_right (·.rel)
end Cx
end LedgerRules.Criterion.UnseenPacks
