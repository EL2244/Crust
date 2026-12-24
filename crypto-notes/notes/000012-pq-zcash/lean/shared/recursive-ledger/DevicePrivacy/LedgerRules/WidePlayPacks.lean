import DevicePrivacy.LedgerRules.KeyNoteMatching
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Public packs of two wide plays correspond: versions that were shown, offers, and what strangers make of them. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles} {π} {S : Term → Term → Prop}
theorem inp_at {k m} (h : p.ms[k]? = some m) : inp p k = m.input := by simp [inp, h]
theorem pr_eq_half (u : BiU S) {a a' : Doc Term} (x : PR (C2 S) a a') : ∀ {b'}, PR (C2 S) a b' → a' = b' := by
  induction x with
  | w r => intro _ y; cases y with | w s => rw [(u _ _ _ _ r s).1 rfl]
  | n | nil => intro _ y; cases y; rfl
  | cons _ _ i j => intro _ y; cases y with | cons s t => rw [i s, j t]
  | set _ i => intro _ y; cases y with | set s => rw [i s]
theorem pr_eq (u : BiU S) {a a' b b' : Doc Term} (x : PR (C2 S) a a') (y : PR (C2 S) b b') : a = b ↔ a' = b' :=
  ⟨fun e => pr_eq_half u x (e ▸ y), fun e => pr_eq_half u.flip (x.flip.mono fun _ _ _ _ => Cl.flip) (e ▸ y.flip.mono fun _ _ _ _ => Cl.flip)⟩
section
variable {α β : Type} {Q : α → β → Prop} {f : α → Bool} {g : β → Bool} {l l'} (h : LR Q l l') (m : ∀ a b, Q a b → f a = g b)
include h m
theorem LR.filter : LR Q (l.filter f) (l'.filter g) :=
  h.ind (M := fun l l' => LR Q (l.filter f) (l'.filter g)) lr_nil fun a b _ _ r _ i => by
    rw [List.filter_cons, List.filter_cons, m a b r]; split; exact lr_cons.2 ⟨r, i⟩; exact i
theorem LR.any : l.any f = l'.any g :=
  h.ind (M := fun l l' => l.any f = l'.any g) rfl fun a b _ _ r _ i => by rw [List.any_cons, List.any_cons, m a b r, i]
theorem LR.find : (l.find? f = none ∧ l'.find? g = none) ∨ ∃ a b, l.find? f = some a ∧ l'.find? g = some b ∧ Q a b :=
  h.ind (M := fun l l' => (l.find? f = none ∧ l'.find? g = none) ∨ ∃ a b, l.find? f = some a ∧ l'.find? g = some b ∧ Q a b) (.inl ⟨rfl, rfl⟩)
    fun a b _ _ r _ i => by
      rw [List.find?_cons, List.find?_cons, m a b r]; cases g b; exact i; exact .inr ⟨a, b, rfl, rfl, r⟩
end
theorem LR.flat {α β : Type} {Q : α → β → Prop} {l l'} (h : LR (LR Q) l l') : LR Q l.flatten l'.flatten := by
  rw [← List.flatMap_id, ← List.flatMap_id]; exact h.flatMap fun _ _ => id
theorem LR.mem {α β : Type} {Q : α → β → Prop} {l l'} (h : LR Q l l') {a} (m : a ∈ l) : ∃ b ∈ l', Q a b :=
  let ⟨_, e⟩ := List.mem_iff_getElem?.1 m; let ⟨b, e, r⟩ := h.get e; ⟨b, List.mem_of_getElem? e, r⟩
theorem LR.swap {α β : Type} {Q : α → β → Prop} {l l'} (h : LR Q l l') : LR (flip Q) l' l := ⟨h.1.symm, fun k a b x y => h.2 k b a y x⟩
theorem ER.c2flip {a b} (h : ER (C2 S) a b) : ER (C2 (flip S)) b a := pr_ent.1 ((pr_ent.2 h).flip.mono fun _ _ _ _ => Cl.flip)
theorem agg_lr (u : BiU S) {X lt lt'} {A A' : Arch Term X} {op ks ks' l st l' st'} (h : LR (LR (ER (C2 S))) ks ks')
    (a : ∀ d, op = .lift d → A.views.length = A'.views.length ∧ ∀ (j : Nat) a a', A.ancs[j]? = some a → A'.ancs[j]? = some a' →
      C2 S (a.word (symOps lt) P) (a'.word (symOps lt') P))
    (e : agg (symOps lt) P A op ks = some (l, st)) (e' : agg (symOps lt') P A' op ks' = some (l', st')) : LR (ER (C2 S)) l l' := by
  cases op with
  | merge => simp only [agg] at e e'; split at e <;> cases e; split at e' <;> cases e'; exact h.flat
  | cut =>
    rcases ks with _ | ⟨k, r⟩; · cases e
    rcases ks' with _ | ⟨k', r'⟩; · cases e'
    cases e; cases e'
    refine (lr_cons.1 h).1.filter fun y y' s => congrArg _ ((lr_cons.1 h).2.flat.any fun z z' t => Bool.eq_iff_iff.2 ?_)
    rw [beq_iff_eq, beq_iff_eq, ← Laws.body, ← Laws.body]
    exact pr_eq u (pr_cons.1 (pr_ent.2 t)).1 (pr_cons.1 (pr_ent.2 s)).1
  | lift d =>
    rcases ks with _ | ⟨k, _ | _⟩ <;> try cases e
    rcases ks' with _ | ⟨k', _ | _⟩ <;> try cases e'
    obtain ⟨x, s, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; cases e
    obtain ⟨x', s', e⟩ := Option.bind_eq_some_iff.1 e'; obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; cases e
    obtain ⟨n, w⟩ := a d rfl
    exact (lr_cons.1 h).1.map fun y y' t => ⟨t.hd, ⟨t.num.1, t.num.2.1, by rw [n]⟩, t.cmF, t.pairs, w _ _ _ s (n ▸ s')⟩
theorem wire_leaf {lt a w i} : (dParts [(⟨0, a, w, [i], []⟩ : Piece Term)]).wire lt = dParts [⟨0, a, w, [i], []⟩] := by
  simp [dParts, Piece.doc, Doc.bag, Doc.list, Doc.wire, Doc.toList, Doc.sortOn]
theorem pr_piece {Q} {a b : Piece Term} : PR Q a.doc b.doc ↔ Q a.word b.word ∧ (a.rank = b.rank ∧ a.anc = b.anc) ∧ LR Q a.live b.live ∧ LR Q a.dead b.dead := by
  have := @pr_ws Q; simp only [Doc.ws] at this
  simp only [Piece.doc, Doc.bag, Doc.list, pr_cons, pr_w, pr_n, pr_set, pr_nil, this, and_true, Int.natCast_inj, and_assoc]
theorem pr_parts {Q a b} : PR Q (dParts a) (dParts b) ↔ LR (fun x y : Piece Term => PR Q x.doc y.doc) a b := pr_set.trans pr_dl
theorem dp_parts {Q} {a b : List (Piece Term)} (h : PR Q (dParts a) (dParts b)) : DP Q (dParts a) (dParts b) :=
  dp_bag ((pr_parts.1 h).mono fun x _ y _ r => by
    obtain ⟨a, ⟨b, c⟩, d, e⟩ := pr_piece.1 r; rw [Piece.doc, Piece.doc, b, c]
    exact .cons (.w a) (.cons (.n _) (.cons (.n _) (.cons (dp_bag (d.mono fun _ _ _ _ => .w)) (.cons (dp_bag (e.mono fun _ _ _ _ => .w)) .nil)))))
theorem sort_doc {α Q lt lt'} {f : α → Doc Term} (i : ∀ a b, f a = f b → a = b) (t0 : StrictTotal lt) (t : StrictTotal lt') (o : OrdPair lt lt' Q) {k k'}
    (h : LR (fun x y => PR Q (f x) (f y)) k k') : LR (fun x y => PR Q (f x) (f y)) (Doc.sortOn lt f k) (Doc.sortOn lt' f k') := by
  obtain ⟨m, u, v⟩ := lr_permL (List.mergeSort_perm k _).symm h
  have a := sort_sorted t0 f k
  have b : m.Pairwise fun a b => (Doc.cmp lt' (f a) (f b) != .gt) = true := by
    rw [List.pairwise_iff_getElem] at a ⊢
    intro i j x y l
    rw [← cmp_pr o (u.2 i _ _ (List.getElem?_eq_getElem (u.1 ▸ x)) (List.getElem?_eq_getElem x)) (u.2 j _ _ (List.getElem?_eq_getElem (u.1 ▸ y)) (List.getElem?_eq_getElem y))]
    exact a i j _ _ l
  rw [← sort_perm_eq t i v, show Doc.sortOn lt' f m = m from List.mergeSort_of_pairwise b]; exact u
theorem pT_lr (u : BiU S) {lt lt'} (t0 : StrictTotal lt) (t : StrictTotal lt') (o : OrdPair lt lt' (C2 S)) (op) {ks ks' : List (PP Term)} {k k'}
    (h : LR (fun a b => PR (C2 S) (dParts a.2) (dParts b.2)) ks ks') (g : LR (ER (C2 S)) k k') :
    PR (C2 S) (dParts (pT (symOps lt) P op ks k)) (dParts (pT (symOps lt') P op ks' k')) := by
  have c : ∀ a b, C2 S a b → (idT (symOps lt) P k).contains a = (idT (symOps lt') P k').contains b := fun a b r => Bool.eq_iff_iff.2 (by
    rw [List.contains_iff_mem, List.contains_iff_mem, mem_idT, mem_idT]
    exact ⟨fun ⟨z, m, e⟩ => let ⟨z', m', s⟩ := g.mem m; ⟨z', m', (u _ _ _ _ s.hd.m r).1 e⟩, fun ⟨z, m, e⟩ => let ⟨z', m', s⟩ := g.swap.mem m; ⟨z', m', (u _ _ _ _ s.hd.m r).2 e⟩⟩)
  have s : LR (fun x y : Piece Term => PR (C2 S) x.doc y.doc) (srcT op ks) (srcT op ks') := by
    unfold srcT; split; exact h.flatMap fun _ _ => pr_parts.1; exact (h.cut 1).1.flatMap fun _ _ => pr_parts.1
  refine pr_parts.2 (sort_doc (fun a b => (piece_inj a b).1) t0 t o ((s.filter fun a b r => (pr_piece.1 r).2.2.1.any c).map fun a b r => ?_))
  obtain ⟨a1, a2, a3, a4⟩ := pr_piece.1 r
  exact pr_piece.2 ⟨a1, a2, a3.filter c, (sort_doc (f := .w) (fun _ _ => Doc.w.inj) t0 t o
    ((a4.app (a3.filter fun a b r => congrArg (!·) (c a b r))).mono fun _ _ _ _ => .w)).mono fun _ _ _ _ => pr_w.1⟩
/-- release words of corresponding packs -/
inductive RelR (p q : KP P two R accts roles) (π : Nat → Nat → Prop) : Nat → Nat → Prop
  | ver {k j v k1 r f an e d n y ht a v' k2 r' d' n' y' a'} : Sh p k j v k1 r f an e d n y ht a → Sh q k j v' k2 r' f an e d' n' y' ht a' →
      π (3 * r) (3 * r') → RelR p q π (k1 + 1) (k2 + 1)
  | off {k v l v' l'} : p.x[k]? = some (.offer v l) → q.x[k]? = some (.offer v' l') → RelR p q π (k + 1) (k + 1)
  | agg {k v t op l v' t' l'} : Agg p k v t op l → Agg q k v' t' op l' → RelR p q π (k + 1) (k + 1)
structure PkR (p q : KP P two R accts roles) (π S) (y : PackRec (designQ P two R Term (symOps p.lt))) (y' : PackRec (designQ P two R Term (symOps q.lt))) : Prop where
  pack : LR (ER (C2 S)) y.pack.1 y'.pack.1
  parts : PR (C2 S) (dParts y.pack.2) (dParts y'.pack.2)
  ok : OkR p.lt P (C2 S) y.oks y'.oks
  ok' : OkR q.lt P (C2 (flip S)) y'.oks y.oks
  rel : RelR p q π y.rel y'.rel
theorem okd_iff {y} : okd p y = true ↔ ∀ z ∈ (show Pack Term from y.pack.1), z.1.coin % 2 = 0 ∨ z.1.m (symOps p.lt) P ∈ y.oks := by
  refine List.all_eq_true.trans (List.forall_mem_map.trans ?_)
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]; rfl
theorem okd_half {y y'} (h : LR (ER (C2 (flip S))) y'.pack.1 y.pack.1) (o : OkR p.lt P (C2 S) y.oks y'.oks) (a : okd p y = true) : okd q y' = true :=
  okd_iff.2 fun z m => by
    obtain ⟨x, mx, r⟩ := h.mem m
    refine Classical.or_iff_not_imp_left.2 fun od => ?_
    rw [r.hd.num.2.2.2.2] at od
    exact o _ _ od ((okd_iff.1 a x mx).resolve_left od) (r.hd.m (lt := q.lt) (lt' := p.lt)).flip
theorem PkR.okd {y y'} (h : PkR p q π S y y') : okd p y = okd q y' := Bool.eq_iff_iff.2
  ⟨okd_half (h.pack.swap.mono fun _ _ _ _ => ER.c2flip) h.ok, okd_half (S := flip S) h.pack h.ok'⟩
theorem OkR.oksIn {lt lt' S a b} {k k' : PP Term} (h : OkR lt P (C2 S) a b) (g : ∀ y ∈ k.1, ∀ z, C2 S (y.1.m (symOps lt) P) z → ∃ y' ∈ k'.1, y'.1.m (symOps lt') P = z) :
    OkR lt P (C2 S) (oksIn (c := designQ P two R Term (symOps lt)) k a) (oksIn (c := designQ P two R Term (symOps lt')) k' b) := fun x z od m r => by
  obtain ⟨m, t⟩ := List.mem_filter.1 m; obtain ⟨_, t0, e⟩ := List.any_eq_true.1 t; obtain ⟨y, t1, rfl⟩ := List.mem_map.1 t0
  obtain ⟨y', t', e'⟩ := g y t1 z ((beq_iff_eq.1 e : y.1.m (symOps lt) P = _) ▸ r)
  exact List.mem_filter.2 ⟨h x z od m r, List.any_eq_true.2 ⟨_, List.mem_map_of_mem t', beq_iff_eq.2 e'⟩⟩
theorem lr_ids {lt lt' S} (u : BiU S) {k k' : Pack Term} (h : LR (ER (C2 S)) k k') : ∀ y ∈ k, ∀ z, C2 S (y.1.m (symOps lt) P) z → ∃ y' ∈ k', y'.1.m (symOps lt') P = z := fun y m z r =>
  let ⟨_, m⟩ := List.mem_iff_getElem?.1 m; let ⟨y', a, b⟩ := h.get m; ⟨y', List.mem_of_getElem? a, (u _ _ _ _ b.hd.m r).1 rfl⟩
theorem LR.src {α β} {Q : α → β → Prop} {l l'} (h : LR Q l l') (b : Bool) : LR Q (if b then l else l.take 1) (if b then l' else l'.take 1) := by cases b; exact (h.cut 1).1; exact h
theorem OkR.flat {α β lt Q} {f : α → List Term} {g : β → List Term} {l l'} (h : LR (fun a b => OkR lt P Q (f a) (g b)) l l') :
    OkR lt P Q (l.flatMap f) (l'.flatMap g) := fun x z od m r =>
  let ⟨_, ma, m⟩ := List.mem_flatMap.1 m; let ⟨b, mb, o⟩ := h.mem ma; List.mem_flatMap.2 ⟨b, mb, o x z od m r⟩
variable (c : Cx p q π S)
include c
namespace Cx
theorem okV {k j v k1 r f an e d n y ht a v' k2 r' d' n' y' a'} (s : Sh p k j v k1 r f an e d n y ht a) (s' : Sh q k j v' k2 r' f an e d' n' y' ht a')
    (g : ER (C2 S) (bodyOf p d n f e, ht, a) (bodyOf q d' n' f e, ht, a')) : OkR p.lt P (C2 S) y.oks y'.oks := fun h z od m w => by
  have e := s.eq.2.2.2.2.1 _ m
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
    (∀ r f an e, Ver p k v r f an e → ∃ j, j + 1 < p.ms.length ∧ Sent p j v) → ∃ y', q.w.pack? v' = some y' ∧ PkR p q π S y y' := by
  intro k; induction k using Nat.strongRecOn with | _ k ih => ?_
  intro v v' y md u m pb
  rcases id md with ⟨_, _, _, _, x⟩ | ⟨_, x⟩ | ⟨tip, op, args, x⟩
  · obtain ⟨j, l, h⟩ := pb _ _ _ _ x
    obtain ⟨d, n, _, _, _, v2, _, r', d', n', y', _, s, s', w, _, _, _, g⟩ := c.verM h.at x
    cases u.symm.trans s.pack
    obtain rfl : v' = v2 := by
      rw [s.has.packE c.F x] at m
      rcases pack_or c.g' v' with ⟨_, _, _, _, _, t⟩ | e'
      · obtain ⟨_, _, _, _, _, _, z, _⟩ := c.F'.ver _ _ _ _ _ _ t; obtain ⟨_, _, _, hs⟩ := c.F'.has z
        rw [hs.packE c.F' t] at m
        exact (t.eq c.F' s'.ver (.inr (by have := (c.bij _ _ _ _ (c.same s.has hs m).1 w).1 rfl; omega))).2.1
      · rw [e'] at m; cases m
    refine ⟨y', s'.pack, ?_, ?_, c.okV s s' (g l).1, c.symm.okV s' s (g l).1.c2flip, ?_⟩
    · rw [s.eq.1, s'.eq.1]; exact lr_cons.2 ⟨(g l).1, lr_nil⟩
    · have z := (c.sentM h s'.pk s.pack s'.pack).2 l
      rw [s.eq.2.2.2.2.2, s'.eq.2.2.2.2.2] at z ⊢; rwa [wire_leaf, wire_leaf] at z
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
      exact ⟨y', b1, pr_pack.1 (pr_cons.1 (pr_cons.1 (pr_cons.1 i).2).1).1, (pr_cons.1 (pr_cons.1 (pr_cons.1 i).2).1).2, c.pb.oks _ _ _ _ _ _ _ x z u b1, c.pb'.oks _ _ _ _ _ _ _ z x b1 u, by rw [a3, b3]; exact .off x z⟩
  · obtain ⟨_, x0⟩ := id x
    obtain ⟨_, z, ev⟩ := c.ev x0
    cases ev with
    | quiet x => exact x.elim
    | @agg _ _ _ _ _ _ _ _ tip' args' _ w et dm =>
      cases (plain_ev c.g' (List.mem_of_getElem? z) :)
      cases c.nameM (c.notVer md fun _ _ _ _ ⟨_, _, t⟩ => nomatch t.symm.trans x0) m w
      have x' : Agg q k v' tip' op args' := ⟨_, z⟩
      obtain ⟨_, ks, nd, l, st, a1, a2, a3, a4, a5, a6, a7, a8, a9, aa⟩ := c.F.agg _ _ _ _ _ x
      obtain ⟨y', ks', nd', l', st', b1, b2, b3, _, _, b6, b7, b8, b9, ba⟩ := c.F'.agg _ _ _ _ _ x'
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
            exact ⟨j, by omega, _, ej, e2⟩
          | offer => cases beq_iff_eq.1 pe; obtain ⟨_, _, _, _, _, _, _, _, e⟩ := no (.inr (.inl ⟨_, ej⟩)); cases e
          | agg =>
            cases beq_iff_eq.1 pe; cases (plain_ev c.g (List.mem_of_getElem? ej) :)
            obtain ⟨_, _, _, _, _, _, _, _, e⟩ := no (.inr (.inr ⟨_, _, _, _, ej⟩)); cases e
          | _ => cases pe
        cases pa'.symm.trans (B.2 i a' t' ea' s'); exact r
      have pk : LR (ER (C2 S)) y.pack.1 y'.pack.1 := by
        rw [a7, b7]
        refine sort_lr p.ord q.ord c.pb.ord (agg_lr c.u (g.map fun _ _ r => r.pack) (fun d e => ?_) a6 b6)
        cases et d e
        exact c.pb.lift _ _ _ (a4.imp_right fun ⟨j, l, r⟩ => ⟨j, by omega, r⟩) a3 b3
      have pt : PR (C2 S) (dParts y.pack.2) (dParts y'.pack.2) := by
        rw [aa, ba]; exact pT_lr c.u p.ord q.ord c.pb.ord op (g.map fun _ _ r => r.parts) pk
      refine ⟨y', b1, pk, pt, a8 ▸ b8 ▸ (OkR.flat ((g.src _).mono fun _ _ _ _ r => r.ok)).oksIn (lr_ids c.u pk),
        a8 ▸ b8 ▸ (OkR.flat ((g.src _).swap.mono fun _ _ _ _ r => r.ok')).oksIn (lr_ids c.u.flip (pr_pack.1 ((pr_pack.2 pk).flip.mono fun _ _ _ _ => Cl.flip))), ?_⟩
      rw [a9, b9]
      rcases g.find (f := fun x => dPP x.pack == dPP y.pack) (g := fun x => dPP x.pack == dPP y'.pack) fun t t' r => Bool.eq_iff_iff.2 (by
        rw [beq_iff_eq, beq_iff_eq]; exact pr_eq c.u (.cons (pr_pack.2 r.pack) r.parts) (.cons (pr_pack.2 pk) pt)) with ⟨e, e'⟩ | ⟨_, _, e, e', r⟩ <;> rw [e, e']
      · exact .agg x x'
      · exact r.rel
/-- a shown pack that is no version -/
theorem showR {k j v y k'} (h : PackAt p k j v) (u : p.w.pack? v = some y) (md : Made p k' v) (n : ∀ r f an e, ¬ Ver p k' v r f an e) :
    ∃ v' y', PackAt q k j v' ∧ q.w.pack? v' = some y' ∧ PkR p q π S y y' ∧
      (k + 1 < p.ms.length → PR (C2 S) (relW (env p) y.rel) (relW (env q) y'.rel)) :=
  let ⟨v', h', m, z⟩ := c.packM h; let ⟨y', u', r⟩ := c.pubR k' v v' y md u m fun _ _ _ _ x => (n _ _ _ _ x).elim
  ⟨v', y', h', u', r, fun l => (z y y' u u' l).2⟩
end Cx
end DevicePrivacy.LedgerRules.Criterion
