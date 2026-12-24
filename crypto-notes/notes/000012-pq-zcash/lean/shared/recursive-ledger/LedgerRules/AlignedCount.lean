import LedgerRules.AlignedPassiveRuns
/-! Count without hostile moves: aligned twins show one frame. -/
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.UnseenPacks
open TwoOrders LedgerRules.ChainCircuits List LedgerRules.Priv.TallyMatch PaymentKeys
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q r : KP P two R accts roles}
theorem dm_refl : ∀ d : Doc Nat, DM Eq d d
  | .w _ => .w rfl | .n k => .n k | .nil => .nil | .cons a b => .cons (dm_refl a) (dm_refl b) | .set d => (dm_refl d).toSet
theorem oeq_drop (e : OEq p.lt q.lt (p.seen 0) (q.seen 0)) : OEq p.lt q.lt (p.seen 1) (q.seen 1) := by
  obtain ⟨-, u, o⟩ := oeq_iff.1 e
  have z := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  generalize Z _ _ = S at u o z
  refine oeq_of u o ?_
  simp only [Play.seen, pr_cons, pr_list, drop_zero, map_drop] at z ⊢
  exact ⟨z.1, (z.2.cut 1).2⟩
theorem zmem {α β} {l : List α} {l' : List β} {i : Nat} {a b} (x : l[i]? = some a) (y : l'[i]? = some b) : (a, b) ∈ l.zip l' :=
  mem_of_getElem? ((getElem?_zip_eq_some (z := (a, b))).2 ⟨x, y⟩)
theorem mid {d e f : Doc Term} (n : d.words.length = f.words.length) {l a b} (h : Cl (Z d e) l a b) : ∃ c, Cl (Z d f) l a c ∧ Cl (Z e f) l b c := by
  induction h with
  | base s =>
    obtain ⟨i, s⟩ := mem_iff_getElem?.1 s; have s := getElem?_zip_eq_some.1 s
    have := getElem?_eq_getElem (n ▸ (List.getElem?_eq_some_iff.1 s.1).1 : i < f.words.length)
    exact ⟨_, .base (zmem s.1 this), .base (zmem s.2 this)⟩
  | num k => exact ⟨_, .num k, .num k⟩ | adv k => exact ⟨_, .adv k, .adv k⟩ | nil => exact ⟨_, .nil, .nil⟩
  | cons _ _ i j => exact let ⟨_, a, b⟩ := i; let ⟨_, c, d⟩ := j; ⟨_, .cons a c, .cons b d⟩
  | h g _ i => exact let ⟨_, a, b⟩ := i; ⟨_, .h g a, .h g b⟩
abbrev nop (p : KP P two R accts roles) : KP P two R accts roles := ⟨p.lt, p.ord, p.ms ++ [.nop], p.w.emit .nop, Criterion.run_snoc p.ok rfl⟩
theorem wide_nop {f x} (h : wide f x = true) : wide f (x ++ [.nop]) = true := by
  simp only [wide, flatMap_append, filterMap_append, flatMap_singleton, filterMap_cons, filterMap_nil, append_nil, any_append, any_cons, any_nil, Bool.or_false,
    all_append, all_cons, all_nil, Bool.and_true, zipIdx_append, zipIdx_singleton, Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, all_eq_true.2 fun y m => ?_⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  have := all_eq_true.1 h.1.1.1.1.1.2 y m
  split
  · rw [take_append_of_le_length (Nat.le_of_lt (List.getElem?_eq_some_iff.1 (mem_zipIdx_iff_getElem?.1 m)).1)]; exact this
  · rfl
theorem shut_tw (s : Priv.DeliverySim.Same r.w p.w) {k a pl} : Shut r k a pl → Shut p k a pl := fun ⟨y, e, c, u, v⟩ =>
  let ⟨x, e', a1, a2, a3, _⟩ := s k y e; ⟨x, e', a2.trans c, a1.trans u, a3.trans v⟩
theorem val_tw (hP : P.Ok) (s : Priv.DeliverySim.Same r.w p.w) {ν a} (v : Val r ν a) : Val p ν a := by
  have o : ∀ {k t n}, OutAt r k t n → OutAt p k t n := fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, shut_tw s e, f⟩
  have c : ∀ {k n}, ChgOf r k n → ChgOf p k n := fun ⟨a, b, e, f⟩ => ⟨a, b, shut_tw s e, f⟩
  cases v with
  | A x y => exact .A (shut_tw s x) y
  | nf e x y z => rw [nf_eq hP, ← nf_eq (p := p) hP]; exact .nf e (shut_tw s x) y z
  | cm x => exact .cm (o x) | pad x => exact .pad (o x) | rcm x => exact .rcm (o x) | cmF f x => exact .cmF f (c x) | rcmF x => exact .rcmF (c x)
  | memo a b => exact .memo a b | rel t => exact .rel t
  | pk a => rw [pk_eq hP, ← pk_eq (p := p) hP]; exact .pk a
theorem tx_tw (hP : P.Ok) (s : Priv.DeliverySim.Same r.w p.w) (x : r.x = p.x) (G : inPlain p.x = true) (F : Forms p) (F' : Forms r) {v} (h : proved p.x v = true) : txD r v = txD p v := by
  obtain ⟨k, _, _, _, _, _, _, vr⟩ := ver_of G h
  obtain ⟨y, _, _, n, _, a1, a2, a3, _, a5, _⟩ := F.ver k _ _ _ _ _ ⟨_, _, vr⟩; obtain ⟨y', _, _, n', _, b1, b2, ⟨_, _, b3, b4⟩, _, b5, _⟩ := F'.ver k _ _ _ _ _ ⟨_, _, x ▸ vr⟩
  obtain ⟨rfl, rfl⟩ := (shut_tw s b2).eq a2; cases a3.eq ⟨_, _, shut_tw s b3, b4⟩
  unfold txD; erw [a1, b1, Option.toList_some, Option.toList_some, flatMap_singleton, flatMap_singleton, a5, b5]
  have : pairOf r = pairOf p := by funext a b c; simp only [pairOf, nf_eq hP]; rfl
  rw [this]; rfl
theorem nm_fn (F : Forms p) {s ν μ a b} (n : Nm p s ν) (m : Nm p s μ) (u : Val p ν a) (v : Val p μ b) : a = b := by
  cases n <;> cases m <;> try exact u.fn v
  case cm.nf => cases u; exact (kind_clash v ‹_›).elim
  case pad.nf => cases u; exact (kind_clash v ‹_›).elim
  case nf.cm => cases v; exact (kind_clash u ‹_›).elim
  case nf.pad => cases v; exact (kind_clash u ‹_›).elim
  case nf.nf s _ _ _ _ _ t => obtain ⟨rfl, _, _, rfl, _, rfl⟩ := s.eq F t (.inr rfl); exact u.fn v
  case cmF.cmF s _ _ _ _ _ t => obtain ⟨rfl, _, _, rfl, _, rfl⟩ := s.eq F t (.inr rfl); exact u.fn v
  case relV.relV s _ _ _ _ _ t => obtain ⟨rfl, _, _, rfl, _, rfl⟩ := s.eq F t (.inr rfl); exact u.fn v
variable {g : CoreLeakView.Dial} {B : List Ev → Bool} (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (ow : P.own = false) (t : Twins P two R g .fresh B)
  (cl : ∀ x, B x = true → allPre inPlain x = true)
include hP hv hl ow t cl
omit hv hl t in
theorem forms_B (h : p.good .fresh B = true) : inPlain p.x = true ∧ Forms p :=
  have ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  have G : inPlain p.x = true := take_length (l := p.x) ▸ all_eq_true.1 (cl _ b) _ (mem_range.2 (Nat.lt_succ_self _))
  ⟨G, (forms_K hP ow (mde := .fresh) (Bool.and_eq_true_iff.2 ⟨a, G⟩)).1⟩
theorem uniq_al (gp : p.good .fresh B = true) (gr : r.good .fresh B = true) (ac : r.act = p.act) (e : OEq p.lt r.lt (p.seen 0) (r.seen 0)) (al : Al p r 0) : p.seen 0 = r.seen 0 := by
  obtain ⟨rx, -, sm, -⟩ := t.eq _ _ p r gp ac
  have gd : ∀ {p : KP P two R accts roles}, p.good .fresh B = true → (nop p).good .fresh inPlain = true ∧ loose roles (nop p).w.ev = true := fun {p} h => by
    have G := (forms_B hP ow cl h).1; obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 a).imp_right fun z =>
        named_sub z fun _ u => (mem_append.1 u).imp_right fun u => by cases mem_singleton.1 u; rfl), (show (nop p).x = p.x ++ [.nop] from reverse_cons) ▸ wide_nop G⟩,
      (loose_calm (x := p.w.ev) fun _ _ m => nomatch all_eq_true.1 (t.cls _ b).1 _ (mem_reverse.2 m)).2⟩
  have sn : ∀ {Q : Term → Term → Prop}, PR Q ((nop p).seen 1) ((nop r).seen 1) ↔ PR Q (p.seen 0) (r.seen 0) := by
    intro Q; simp only [Play.seen, World.emit, map_append, append_nil, drop_one, tail_cons, drop_zero, pr_cons]
    exact and_congr_left' ⟨PR.init, fun h => pr_list.2 ((pr_list.1 h).app (lr_cons.2 ⟨.nil, lr_nil⟩))⟩
  have z1 := sn.2 ((oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base)
  have e1 := oeq_of (oeq_iff.1 e).2.1 (oeq_iff.1 e).2.2 z1
  have x1 : (nop r).x = (nop p).x := congrArg (fun l => reverse (Ev.nop :: l)) (reverse_inj.1 rx)
  have dn : ∀ {p : KP P two R accts roles} {k j : Nat} {b v}, (nop p).x[k]? = some b → (aggArgs b)[j]? = some v → proved (nop p).x v = true →
      p.x[k]? = some b ∧ proved p.x v = true := fun {p k _ _ _} x h s => by
    rw [show (nop p).x = p.x ++ [.nop] from reverse_cons] at x s
    refine ⟨?_, by simpa [proved] using s⟩
    rw [getElem?_append] at x; split at x; exact x; cases mem_singleton.1 (mem_of_getElem? x); cases h
  have c := cx_of (π := Eq) hP hv hl ow (gd gp).1 (gd gr).1 (gd gp).2 (gd gr).2 (fun _ _ _ _ a b => by rw [a, b])
    (fun k a b u v => by rw [x1] at v ⊢; cases u.symm.trans v; exact dm_refl _) e1 fun k l a b j v v' x x' h h' s s' y m _ _ o =>
      al k (by simpa using l) a b j v v' (dn x h s).1 (dn x' h' s').1 h h' (dn x h s).2 (dn x' h' s').2 y m _ _ (o.mono fun s t => (pr_iff.1 z1).2 (s, t))
  refine (sn.1 ((oeq_pr e1).mono fun _ _ _ _ z => c2_eq ((c.sup (.base z)).mono fun a b ⟨s, s', m, ⟨_, n, _, u⟩, _, n', _, v⟩ => .base ?_))).eq
  obtain rfl : s = s' := by cases m <;> first | rfl | (rename_i h; first | rw [keyN_inj h] | rw [Nat.eq_of_mul_eq_mul_left (by decide) h])
  refine nm_fn c.F n ?_ u (val_tw (r := nop r) (p := nop p) hP sm v)
  have vt : ∀ {k v a f an e}, Ver (nop r) k v a f an e → Ver (nop p) k v a f an e := fun ⟨_, _, h⟩ => ⟨_, _, x1 ▸ h⟩
  cases n' with
  | nf b h => exact .nf b (vt h) | cmF h => exact .cmF (vt h) | relV h => exact .relV (vt h) | relO h => exact .relO (x1 ▸ h)
  | relA h => exact let ⟨_, h⟩ := h; .relA ⟨_, x1 ▸ h⟩
  | _ => constructor
theorem count_pas : Count (design P two R) .fresh B shapeM := by
  intro accts roles p q gp gq l e
  have : ∀ d, ∃ d', Fr .fresh B shapeM p p d → Fr .fresh B shapeM p q d' ∧ ∃ r r' : KP P two R accts roles, r.seen 0 = d ∧ r'.seen 0 = d' ∧ r.act = p.act ∧ r'.act = q.act ∧
      OEq p.lt r.lt (p.seen 0) (r.seen 0) ∧ OEq r.lt r'.lt (r.seen 0) (r'.seen 0) ∧ Al r r' 0 ∧ r.good .fresh B = true ∧ r'.good .fresh B = true := fun d => by
    refine (Classical.em _).elim (fun ⟨r, x1, x2, _, x4, x5⟩ => ?_) fun n => ⟨d, fun y => absurd y n⟩
    obtain ⟨r', y1, y2, y3, y4, y5⟩ := whole_al hP hv hl ow t cl x2 gq ((t.eq _ _ p r gp x1).1 ▸ l) (hin_of hv t x2 (Nat.le_refl _) (oeq_trans (oeq_symm (oeq_drop x4)) e))
    exact ⟨_, fun _ => ⟨⟨r', y1, y3, by rw [y2], oeq_trans x4 y4, rfl⟩, r, r', x5, rfl, x1, y1, x4, y4, y5, x2, y3⟩⟩
  obtain ⟨f, k⟩ := Classical.axiomOfChoice this
  refine ⟨f, fun d x => (k d x).1, fun d d' x y z => ?_⟩
  obtain ⟨r, r', rfl, a2, a3, a4, a5, a6, a7, gr, gr'⟩ := (k d x).2; obtain ⟨s, s', rfl, b2, b3, b4, b5, b6, b7, gs, gs'⟩ := (k d' y).2
  have ee : s'.seen 0 = r'.seen 0 := b2.trans (z.symm.trans a2.symm)
  obtain ⟨rx, -⟩ := t.eq _ _ p r gp a3; obtain ⟨rx', -⟩ := t.eq _ _ q r' gq a4
  obtain ⟨sx, -, sm, -⟩ := t.eq _ _ r s gr (b3.trans a3.symm); obtain ⟨sx', -, sm', -⟩ := t.eq _ _ r' s' gr' (b4.trans a4.symm)
  obtain ⟨G, F⟩ := forms_B hP ow cl gr; obtain ⟨G', F'⟩ := forms_B hP ow cl gr'
  refine uniq_al hP hv hl ow t cl gr gs (b3.trans a3.symm) (oeq_trans (oeq_symm a5) b5) fun j lj b b' i v v' u u' h h' pr pr' ⟨w, w'⟩ m x y o => ?_
  rw [sx] at u'; cases u.symm.trans u'; cases h.symm.trans h'
  have tv := tx_tw hP sm sx G F (forms_B hP ow cl gs).2 pr
  obtain ⟨π, bj, _, dm⟩ := shape_inv (show LeakEq (shapeM roles r.x) (shapeM roles r'.x) from rx ▸ rx' ▸ l)
  have gz : ∀ {p : KP P two R accts roles}, p.good .fresh B = true → p.good .fresh inPlain = true ∧ loose roles p.w.ev = true := fun {p} h =>
    ⟨Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 h).1, (forms_B hP ow cl h).1⟩,
      (loose_calm fun _ _ m => nomatch all_eq_true.1 (t.cls _ (Bool.and_eq_true_iff.1 h).2).1 _ (mem_reverse.2 m)).2⟩
  have z0 := (oeq_pr a6).mono (R' := C2 _) fun _ _ _ _ => .base
  have c := cx_of hP hv hl ow (gz gr).1 (gz gr').1 (gz gr).2 (gz gr').2 bj dm (oeq_drop a6) fun k l a b j v v' x x' h h' s s' y m _ _ o =>
    a7 k (by omega) a b j v v' x x' h h' s s' y m _ _ (o.mono fun s t m => by
      refine (pr_iff.1 (?_ : PR (C2 (Z (r.seen 0) (r'.seen 0))) (r.seen 1) (r'.seen 1))).2 (s, t) m
      generalize Z _ _ = S at z0; simp only [Play.seen, pr_cons, pr_list, drop_zero, map_drop] at z0 ⊢; exact ⟨z0.1, (z0.2.cut 1).2⟩)
  obtain ⟨e', x', ev⟩ := c.ev u
  obtain ⟨v', h', pv⟩ : ∃ v', (aggArgs e')[i]? = some v' ∧ proved r'.x v' = true := by
    · obtain ⟨v', s, d⟩ := args_dm ev h
      refine ⟨v', s, (pack_or G' v').elim (fun ⟨_, _, _, _, _, x⟩ => AlignedPlays.proved x) fun e => ?_⟩
      obtain ⟨_, _, _, _, _, x⟩ := ver_of G pr; obtain ⟨_, _, _, _, _, _, z, _⟩ := F.ver _ _ _ _ _ _ x; obtain ⟨_, _, _, hs⟩ := F.has z
      rw [e, hs.packE F x] at d; cases d
  have n := skel_len (pr_iff.1 (c.args u x' h h' pr)).1
  rw [tv] at m; obtain ⟨n0, m⟩ := mem_iff_getElem?.1 m; obtain ⟨m1, m2⟩ := getElem?_zip_eq_some.1 m; cases m1.symm.trans m2
  have m3 := zmem m1 (getElem?_eq_getElem (n ▸ (List.getElem?_eq_some_iff.1 m1).1 : n0 < (txD r' v').words.length))
  obtain ⟨_, o1, o2⟩ := mid (f := r'.seen 0) (skel_len a6.1) o
  have ls : s.ms.length = r.ms.length := by rw [← lens.1, ← lens.1, sx]
  exact (a7 j lj _ _ i v v' u x' h h' pr pv _ m3 _ _ o1).trans (b7 j (ls ▸ lj) _ _ i v v' (sx ▸ u) (sx' ▸ x') h h' (sx ▸ pr) (sx' ▸ pv) _
    (by rw [tv, tx_tw hP sm' sx' G' F' (forms_B hP ow cl gs').2 pv]; exact m3) _ _ (ee ▸ o2)).symm
omit hv hl t cl in
/-- the step of the coupling, hostile moves in: aligned after k moves and alike recipes give the premise of the next clause -/
theorem al_next {k u m v e u' m' v' e' mde} (a : At p k u m v e) (a' : At q k u' m' v' e') (g : (pre p a.post).good mde inPlain = true) (g' : (pre q a'.post).good mde inPlain = true)
    (al : Al (pre p a.pre) (pre q a'.pre) 0) (e1 : OEq p.lt q.lt ((pre p a.post).seen 1) ((pre q a'.post).seen 1)) : Al (pre p a.post) (pre q a'.post) 1 := by
  have sn : ∀ {Q : Term → Term → Prop}, PR Q ((pre p a.post).seen 1) ((pre q a'.post).seen 1) ↔ PR Q ((pre p a.pre).seen 0) ((pre q a'.pre).seen 0) ∧ PR Q m.input m'.input := by
    intro Q; simp only [Play.seen, take_add_one, a.mv, a'.mv, a.view.1, a'.view.1, map_append, append_nil, drop_one, tail_cons, drop_zero, pr_cons]
    exact ⟨fun h => ⟨⟨h.1.init, h.2⟩, h.1.last⟩, fun h => ⟨pr_list.2 ((pr_list.1 h.1.1).app (lr_cons.2 ⟨h.2, lr_nil⟩)), h.1.2⟩⟩
  obtain ⟨z0, zi⟩ := sn.1 (oeq_pr e1)
  have y0 : PR (Z ((pre p a.pre).seen 0) ((pre q a'.pre).seen 0)) _ _ := pr_iff.2 ⟨(pr_iff.1 z0).1, fun _ => id⟩
  have z1 := sn.2 ⟨y0.mono (R' := C2 _) fun _ _ _ _ => .base, zi.mono fun x mx y _ r => by
    obtain ⟨y', s⟩ := Cl.lift (S := Z ((pre p a.pre).seen 0) ((pre q a'.pre).seen 0)) (fun w mw => by
      obtain ⟨j, l, t⟩ := upto_K a.pre mw
      obtain ⟨b, _, h⟩ := y0.left w (mem_append_right _ (Criterion.words_list.2 ⟨_, mem_map_of_mem (f := (·.wire p.lt)) (a := ent p j) (mem_reverse.1 (a.view.2 ▸
        mem_of_getElem? (i := j) (by have := a.lt; rw [getElem?_take_of_lt l, ent, getD_eq_getElem?_getD, getElem?_eq_getElem (by simp [lens.2]; omega)]; rfl))), mem_wire.2 t⟩))
      exact ⟨b, .base h⟩) (der_of_known (input_known a.step x mx))
    cases ((oeq_iff.1 e1).2.1 _ _ _ _ (.base r) (s.mono fun a b h => .base ((pr_iff.1 z0).2 (a, b) h))).1 rfl
    exact s⟩
  intro j lj b b' i w w' x x' h h' s s' y my _ _ o
  have lj : j < k := by simp at lj; omega
  obtain ⟨c1, c2, c3⟩ := tx_pre a (Bool.and_eq_true_iff.1 g).2 (forms_K hP ow g).1 lj x h s
  obtain ⟨d1, d2, d3⟩ := tx_pre a' (Bool.and_eq_true_iff.1 g').2 (forms_K hP ow g').1 lj x' h' s'
  exact al j (by have := a.lt; simp; omega) _ _ i w w' c1 d1 h h' c2 d2 y (c3 ▸ d3 ▸ my) _ _ (o.mono fun s t => (pr_iff.1 z1).2 (s, t))
end LedgerRules.Criterion.UnseenPacks
#print axioms LedgerRules.Criterion.UnseenPacks.count_pas
