import DevicePrivacy.LedgerRules.ShownWordMatching
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The last answers of two plain plays are related by the matching. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles} {π S}
theorem PackAt.eq {k j v v'} (x : PackAt p k j v) (y : PackAt p k j v') : v = v' := by
  rcases x with ⟨_, e, _⟩ | ⟨_, _, _, _, _, e, s⟩ <;> rcases y with ⟨_, e', _⟩ | ⟨_, _, _, _, _, e', s'⟩ <;> cases e.symm.trans e'
  · rfl
  · exact Option.some.inj (s.symm.trans s')
theorem dp_same {α : Type} {Q : Term → Term → Prop} {f : α → Doc Term} (h : ∀ a, DP Q (f a) (f a)) (l) : DP Q (dl f l) (dl f l) :=
  dp_dl ⟨rfl, fun _ a _ u v => Option.some.inj (u.symm.trans v) ▸ h a⟩
theorem dp_roles {Q : Term → Term → Prop} {to to'} (e : to.filter roles.contains = to'.filter roles.contains) :
    DP Q (rolesD (roles := roles) to) (rolesD (roles := roles) to') := by
  unfold rolesD; rw [e]; exact dp_same (f := Role.doc) (fun a => by cases a <;> repeat constructor) _
theorem filt {α β} (f : α → Bool) (g : α → β) (h : β → Bool) (l : List α) :
    ((l.filter f).map g).filter h = l.filterMap fun y => if f y && h (g y) then some (g y) else none := by
  induction l with
  | nil => rfl
  | cons a r ih => cases u : f a <;> cases v : h (g a) <;> simp [u, v, ih]
theorem tree_eq {lt} {a b : Hd Term} (e : a.m (symOps lt) P = b.m (symOps lt) P) : tree (symOps lt) DomainTagNumber.ta a.As = tree (symOps lt) DomainTagNumber.ta b.As := by
  injection e with _ e; have := list_inj e; simp only [List.cons.injEq] at this; exact this.2.2.2.2.2.1
theorem quiet_ent (F : Forms p) {k e m} (h : p.x[k]? = some e) (g : p.ms[k]? = some m) (u : Quiet roles e) :
    (ent p k = .nil ∧ ∃ l, inp p k = .ws l) ∨ ∃ t st fs, inp p k = .tup 2 [t, st, dl dFact fs] ∧ ent p k = dl dFact fs := by
  have a := F.ent k e h; have b := F.kind k e m h g; rw [inp_at g]
  cases e with
  | plan => exact .inl ⟨a, b⟩
  | send | ask => simp only [EntIs, show List.any _ _ = false from u, Bool.false_eq_true, ite_false] at a; exact .inl ⟨a, [], b⟩
  | absorb _ _ _ hon =>
    cases hon
    · obtain ⟨_, _, _, fs, x, y⟩ := a; cases g.symm.trans x; exact .inr ⟨_, _, fs, rfl, y⟩
    · exact .inl ⟨a, [], b⟩
  | credit _ n => cases n <;> first | exact u.elim | exact .inl ⟨a, [], b⟩
  | reveal y => cases y with
    | note n => cases n <;> first | exact u.elim | exact .inl ⟨a, [], b⟩
    | _ => first | exact u.elim | exact .inl ⟨a, [], b⟩
  | _ => first | exact u.elim | exact .inl ⟨a, [], b⟩
abbrev Q (p q : KP P two R accts roles) (π) := C2 (M p q π p.ms.length)
abbrev hd (p : KP P two R accts roles) := (designQ P two R Term (symOps p.lt)).head
variable (c : Cx p q π S)
include c
namespace Cx
theorem qflip {a b} (h : Q p q π a b) : Q q p (flip π) b a := by
  unfold Q; rw [← c.pub.len]; exact h.flip.mono fun _ _ m => .base (M.flip m)
theorem packS {k j v y} (h : PackAt p k j v) (u : p.w.pack? v = some y) : ∃ v' y', PackAt q k j v' ∧ q.w.pack? v' = some y' ∧
    LR (ER (Q p q π)) y.pack.1 y'.pack.1 ∧ DP (Q p q π) (relW (env p) y.rel) (relW (env q) y'.rel) ∧ okd p y = okd q y' ∧
    (Sent p k v → Sent q k v' → PR (Q p q π) (dParts y.pack.2) (dParts y'.pack.2)) := by
  have l := c.at_lt h
  obtain ⟨k', lt, md⟩ := c.F.pack k j v y h u
  by_cases x : ∃ r f an e, Ver p k' v r f an e
  · obtain ⟨_, _, _, _, x⟩ := x
    obtain ⟨d, n, _, _, _, v', _, r', d', n', y', _, s, s', w, sm, _, a, _⟩ := c.verM h x
    cases u.symm.trans s.pack
    refine ⟨v', y', s'.pk, s'.pack, ?_, ?_, s.eq.2.2.1.trans s'.eq.2.2.1.symm, fun t t' => ?_⟩
    · rw [s.eq.1, s'.eq.1]; exact lr_cons.2 ⟨s.er l s' sm w (c.sup a), lr_nil⟩
    · rw [s.eq.2.1, s'.eq.2.1]; exact .w (.base ⟨_, _, .relV w, s.rel l, s'.rel l⟩)
    · rw [s.eq.2.2.2.2.2, s'.eq.2.2.2.2.2]
      exact pr_parts.2 (lr_cons.2 ⟨pr_piece.2 ⟨.base ⟨_, _, .pw w, s.pw l t, s'.pw l t'⟩, ⟨rfl, rfl⟩, lr_cons.2 ⟨(s.er l s' sm w (c.sup a)).hd.m, lr_nil⟩, lr_nil⟩, lr_nil⟩)
  · obtain ⟨v', y', h', u', r, _⟩ := c.showR h u md fun _ _ _ _ z => x ⟨_, _, _, _, z⟩
    refine ⟨v', y', h', u', r.pack.mono fun _ _ _ _ g => g.mono fun _ _ => c.sup, ?_, r.okd, fun _ _ => r.parts.mono fun _ _ _ _ => c.sup⟩
    have r := r.rel; generalize e : y.rel = t at r; generalize e' : y'.rel = t' at r
    cases r with
    | ver s s' w => exact .w (.base ⟨_, _, .relV w, s.rel (c.at_lt s.pk), s'.rel (c.at_lt s.pk)⟩)
    | off x z => exact .w (.base ⟨_, _, .relO, ⟨_, .relO x, ⟨_, rfl, .inr (.inl ⟨c.lt x, _, _, x⟩)⟩, .rel _⟩, _, .relO z, ⟨_, rfl, .inr (.inl ⟨c.lt x, _, _, z⟩)⟩, .rel _⟩)
    | agg x z => exact .w (.base ⟨_, _, .relO, ⟨_, .relA x, ⟨_, rfl, .inr (.inr ⟨⟨_, _, _, _, x⟩, k, l, _, _, _, h, u, e⟩)⟩, .rel _⟩,
        _, .relA z, ⟨_, rfl, .inr (.inr ⟨⟨_, _, _, _, z⟩, k, l, _, _, _, h', u', e'⟩)⟩, .rel _⟩)
theorem idM {y y' r z pl} (g : ER (Q p q π) y y') (s : Shut p r z pl) (e : (hd p y.1).txid = pl.q.hd.m (symOps p.lt) P) :
    ∃ d n f x r' d' n', Has p r d ∧ ChgOf p r n ∧ Out p p.ms.length r f x ∧ π (3 * r) (3 * r') ∧ Has q r' d' ∧ ChgOf q r' n' ∧ Out q p.ms.length r' f x ∧
      d.ord.length = d'.ord.length ∧ (hd q y'.1).txid = d'.pl.q.hd.m (symOps q.lt) P := by
  obtain ⟨f, x, k, j, v, k1, an, l, u, t⟩ := c.T.tree p.ms.length r z pl s (tree_eq e ▸
    (c2_tree (lt := p.lt) (lt' := q.lt) DomainTagNumber.ta g.hd.As).left.mono fun _ m => by obtain ⟨_, _, _, _, v, _⟩ := m; exact .base v.vals)
  obtain ⟨d, n, _, _, _, v', _, r', d', n', _, _, a, a', w, sm, _, b, _⟩ := c.verM u t
  cases (s.eq a.has.shut).2
  exact ⟨d, n, f, x, r', d', n', a.has, a.chg, a.out l, w, a'.has, a'.chg, a'.out l, sm.num.1,
    (c.biU _ _ _ _ g.hd.m (a.er l a' sm w (c.sup b)).hd.m).1 e⟩
theorem hosM {r r' d d' f x} {t : Nat} {y y'} (h : Has p r d) (h' : Has q r' d') (w : π (3 * r) (3 * r')) (o : Out p p.ms.length r f x)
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
theorem hosF {r r' n n' f x fe} (h : ChgOf p r n) (h' : ChgOf q r' n') (w : π (3 * r) (3 * r')) (o : Out p p.ms.length r f x)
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
theorem owed {b b' : Blk Term} (g : LR (LR (ER (Q p q π))) b b') : DP (Q p q π) (owedD p b) (owedD q b') := by
  have : LR (ER (Q p q π)) b.flatten b'.flatten := by rw [← List.flatMap_id, ← List.flatMap_id]; exact g.flatMap fun _ _ => id
  exact dp_bag (((this.map (S := fun a b => ∃ y y', ER (Q p q π) y y' ∧ a = y.1 ∧ b = y'.1) fun y y' e => ⟨y, y', e, rfl, rfl⟩).flatMap
    fun _ _ ⟨_, _, e, u, v⟩ => u ▸ v ▸ c.owedM e).mono fun _ _ _ _ n => (pr_note.2 n).dp (flat_note _))
theorem owedP {a b b' d : Blk Term} (u : a.Perm b) (g : LR (LR (ER (Q p q π))) b b') (v : d.Perm b') : DP (Q p q π) (owedD p a) (owedD q d) := by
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
  obtain ⟨_, _, w', o2, g, _⟩ := c.nr (Nat.zero_lt_of_lt (c.lt e)) (.inr ⟨k, c.lt e, n, i, e, u, o⟩) o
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
      obtain ⟨_, y', b, u', g1, g2, g3, g4⟩ := c.packS a u
      cases a'.eq b
      simp only [u, u'] at x x'
      obtain ⟨_, o, x⟩ := x; obtain ⟨_, o', x'⟩ := x'
      rw [x, x', o l1, o' l2, g3]
      exact .cons (dp_roles r) (.cons (.n _) (.cons g2 (.cons (.cons (dp_pack g1) (dp_parts (g4 ⟨_, h, s⟩ ⟨_, h', s'⟩))) (.cons (c.owed (lr_cons.2 ⟨g1, lr_nil⟩)) .nil))))
    | none =>
      cases u' : q.w.pack? v' with
      | some y => obtain ⟨_, _, b, z, _⟩ := c.symm.packS a' u'; cases a.eq b; cases u.symm.trans z
      | none => simp only [u, u'] at x x'; rw [x, x']; exact .cons (dp_roles r) (.n _)
  | mine m =>
    cases (plain_ev c.g (List.mem_of_getElem? h) :); cases (plain_ev c.g' (List.mem_of_getElem? h') :)
    obtain ⟨ks, _, w, o, x⟩ := x; obtain ⟨ks', _, w', o', x'⟩ := x'
    have w := mapM_at w; have w' := mapM_at w'
    have g : LR (fun y y' => LR (ER (Q p q π)) y.pack.1 y'.pack.1 ∧ DP (Q p q π) (relW (env p) y.rel) (relW (env q) y'.rel)) ks ks' := by
      refine ⟨by rw [← w.1, ← w'.1, (dm_map m).1], fun j y y' a a' => ?_⟩
      obtain ⟨v, v', b, b'⟩ := some_of (dm_map m).1 (i := j) (w.1 ▸ (List.getElem?_eq_some_iff.1 a).1)
      obtain ⟨_, _, t, u', g1, g2, _⟩ := c.packS (.inr ⟨_, _, _, _, _, h, b⟩) (w.2 j v y b a)
      cases t.eq (.inr ⟨_, _, _, _, _, h', b'⟩); cases u'.symm.trans (w'.2 j _ y' b' a')
      exact ⟨g1, g2⟩
    have g1 := g.map (f := (·.pack.1)) (g := (·.pack.1)) fun _ _ z => z.1
    rw [x, x', o l1, o' l2]
    exact .cons (.n _) (.cons (dp_dl (g.mono fun _ _ _ _ z => z.2)) (.cons (dp_dBlk (srtB_perm _) (g1.mono fun _ _ _ _ => dp_pack) (srtB_perm _))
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
      rw [x, x', o l1, o' l2, i1]; exact .cons (.n _) (.cons .nil (.cons (.set (dp_blk g) (.refl _)) (.cons (c.owed g) .nil)))
    · rw [x, x', i1]; exact .cons (.n _) (.cons (.set (dp_blk g) (.refl _)) .nil)
  | credit => rw [c.T.credit _ _ _ _ _ h, c.T'.credit _ _ _ _ _ h']; exact .n _
  | offer =>
    obtain ⟨_, _, _, a, _, x⟩ := x; obtain ⟨_, _, _, a', _, x'⟩ := x'
    rw [inp_at a, inp_at a'] at i; rw [x, x']
    exact .cons (.w (.base ⟨_, _, .relO, ⟨_, .relO h, ⟨_, rfl, .inr (.inl ⟨by omega, _, _, h⟩)⟩, .rel _⟩, _, .relO h', ⟨_, rfl, .inr (.inl ⟨by omega, _, _, h'⟩)⟩, .rel _⟩))
      (have z := pr_cons.1 ((pr_cons.1 (pr_cons.1 i).2).1.mono fun _ _ _ _ => c.sup); .cons (dp_pack (pr_pack.1 z.1)) (dp_parts z.2))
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
end DevicePrivacy.LedgerRules.Criterion
