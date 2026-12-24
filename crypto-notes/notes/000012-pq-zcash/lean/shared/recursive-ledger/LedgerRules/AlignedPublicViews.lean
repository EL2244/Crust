import LedgerRules.PublicCorrespondence
import LedgerRules.HonestPackSources
import LedgerRules.TwinWholeRuns
import LedgerRules.PlainStepReadBack
/-! What is public corresponds, when strangers also read unseen packs. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion
/-- pack v holds an offer -/
def mixed : List Ev → Nat → Bool
  | [], _ => false | e :: r, v => mixed r v || match e with | .offer u _ => u == v | .agg u _ _ _ a _ => u == v && a.any (mixed r) | _ => false
/-- (1) C has seen all that went into pack v; (2) an unseen payment may have been cut out of v -/
def seenAll (C : List Role) : List Ev → Nat → Bool × Bool
  | [], _ => (false, false)
  | e :: r, v => let s := seenAll C r; match e with
    | .agg u _ _ op a _ => if u == v then (a.all (s · |>.1), !a.all (s · |>.1) && (op == .cut || a.any (s · |>.2))) else s v
    | e => ((s v).1 || pubE C v e && !(s v).2, (s v).2)
def looseE (C : List Role) (r : List Ev) : Ev → Bool | .agg _ _ _ _ a _ => a.all (seenAll C r · |>.1) || !a.any (mixed r) | _ => true
/-- A stranger mixes offers only with packs that C has seen whole (the machine's mixOk, but for packs with unseen cuts). Newest first. -/
def loose (C : List Role) : List Ev → Bool
  | [] => true | e :: r => looseE C r e && loose C r
namespace UnseenPacks
def lax (C : List Role) : List Ev → Bool | [] => true | e :: r => (looseE C r e && pe e) && lax C r
theorem lax_of {C} : ∀ {x}, loose C x = true → (∀ e ∈ x, pe e = true) → lax C x = true
  | [], _, _ => rfl
  | e :: _, h, g => by rw [lax, (Bool.and_eq_true_iff.1 h).1, g e (.head _), lax_of (Bool.and_eq_true_iff.1 h).2 fun a m => g a (.tail _ m)]; rfl
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {S : Term → Term → Prop}
  {w v : World (KC P two R lt)} {w' v' : World (KC P two R lt')}
theorem agg_step {a tip op args} (h : step (symEnv accts roles lt) w (.agg a tip op args) = some v) : ∃ x ok, v.ev = .agg w.packs.length a tip op args ok :: w.ev ∧
    v.packs = w.packs ++ [x] ∧ v.KC = w.KC ∧ ∀ k, x = some k → ∃ (hs : List (PackRec (KC P two R lt))) (A : Arch Term (Win Term)) (l : Pack Term) (st : _), args.mapM w.pack? = some hs ∧
      agg (symOps lt) P A op (hs.map (·.pack)) = some (l, st) ∧ l.Perm k.pack ∧ k.oks = oksIn k.pack ((if op == .merge then hs else hs.take 1).flatMap (·.oks)) := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  cases h
  refine ⟨_, _, rfl, rfl, rfl, fun k e => ?_⟩
  obtain ⟨hs, hh, e⟩ := bind_some e
  have : ∃ z, (KC P two R lt).agg n.chain op (hs.map (·.pack)) ((symEnv accts roles lt).coin w.t) = some z ∧ k.pack = z.1 ∧ k.oks = oksIn k.pack ((if op == .merge then hs else hs.take 1).flatMap (·.oks)) := by
    cases op <;> (obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨z, a, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e
                  cases e; exact ⟨z, a, rfl, rfl⟩)
  obtain ⟨_, a, b, c⟩ := this; obtain ⟨y, a', rfl⟩ := Option.map_eq_some_iff.1 a
  exact ⟨hs, _, y.1, y.2, hh, a', b ▸ (List.mergeSort_perm _ _).symm, c⟩
theorem agg_keep {X} {A : Arch Term X} {op ks l st} (h : agg (symOps lt) P A op ks = some (l, st)) (n : op ≠ .cut) : ∀ y ∈ ks.flatten, ∃ z ∈ l, z.1 = y.1 := by
  intro y m
  unfold agg at h; split at h
  · split at h <;> cases h; exact ⟨y, m, rfl⟩
  · exact absurd rfl n
  · obtain ⟨an, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact ⟨_, List.mem_map_of_mem (by simpa using m), rfl⟩
  · cases h
theorem agg_from {X} {A : Arch Term X} {op l st α} {f : α → Pack Term} {hs : List α} (h : agg (symOps lt) P A op (hs.map f) = some (l, st)) :
    ∀ y ∈ l, ∃ x ∈ (if op == .merge then hs else hs.take 1), ∃ z ∈ f x, z.1 = y.1 := fun y m => by
  cases op with
  | merge => simp only [agg] at h; split at h <;> cases h; obtain ⟨_, a, b⟩ := List.mem_flatten.1 m; obtain ⟨x, c, rfl⟩ := List.mem_map.1 a; exact ⟨x, c, y, b, rfl⟩
  | cut => cases hs <;> cases h; exact ⟨_, .head _, y, (List.mem_filter.1 m).1, rfl⟩
  | lift =>
    rcases hs with _ | ⟨x, _ | _⟩ <;> try cases h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h
    obtain ⟨z, a, rfl⟩ := List.mem_map.1 m; exact ⟨x, .head _, z, a, rfl⟩
variable (roles w) in
def Lo : Prop := lax roles w.ev = true → ∀ i, (w.packs.length ≤ i → seenAll roles w.ev i = (false, false) ∧ mixed w.ev i = false) ∧ ∀ k, w.pack? i = some k →
  (k.oks ⊆ w.KC ∨ okW k = true) ∧ (mixed w.ev i = false → okW k = true) ∧ ((seenAll roles w.ev i).1 = true → k.oks ⊆ w.KC) ∧
  ((seenAll roles w.ev i).2 = false → ∀ id ∈ k.oks, id ∈ ids (o := symOps lt) (P := P) k.pack ∨ id ∈ w.KC)
theorem lo_step {G m} (i : Inv (symEnv accts roles lt) w G) (h : Lo roles w) (s : step (symEnv accts roles lt) w m = some v) : Lo roles v := by
  intro c j
  have le := (step_ok i s).le
  have bk : ∀ k, j < w.packs.length → v.pack? j = some k → w.pack? j = some k := fun k l a =>
    have := List.getElem?_eq_getElem l; pack?_iff.2 (this.trans ((pre_get le.packs this).symm.trans (pack?_iff.1 a)))
  by_cases ag : ∃ a t op l, m = .agg a t op l
  · obtain ⟨a, t, op, args, rfl⟩ := ag
    obtain ⟨x, ok, e1, e2, e3, f⟩ := agg_step s
    rw [e1] at c ⊢; obtain ⟨c1, c⟩ := Bool.and_eq_true_iff.1 c
    replace c1 := (Bool.and_eq_true_iff.1 c1).1
    simp only [seenAll, mixed, e3]
    by_cases q : w.packs.length = j
    case neg =>
      have q' : (w.packs.length == j) = false := beq_false_of_ne q
      simp only [q', Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
      refine ⟨fun l => (h c j).1 (Nat.le_trans le.packs.length_le l), fun k a => (h c j).2 k (bk k ?_ a)⟩
      have := (List.getElem?_eq_some_iff.1 (pack?_iff.1 a)).1; rw [e2] at this; simp at this; omega
    subst q
    refine ⟨fun l => by rw [e2] at l; simp at l; omega, fun k a => ?_⟩
    obtain ⟨hs, A, l, st, g1, g2, g3, g4⟩ := f k (Option.some.inj (List.getElem?_concat_length.symm.trans (e2 ▸ pack?_iff.1 a)))
    have ar : ∀ y ∈ hs, ∃ u ∈ args, _ := fun y my => let ⟨u, mu, e⟩ := mapM_mem g1 y my; ⟨u, mu, (h c u).2 y e⟩
    have sb : ∀ y ∈ (if op == .merge then hs else hs.take 1), y ∈ hs := fun y m => by split at m; exact m; exact List.mem_of_mem_take m
    have pb : (args.all (seenAll roles w.ev · |>.1)) = true → k.oks ⊆ w.KC := fun z id q => by
      obtain ⟨y, my, q⟩ := List.mem_flatMap.1 (oksIn_sub (g4 ▸ q :)); obtain ⟨u, mu, r⟩ := ar y (sb y my)
      exact r.2.2.1 (List.all_eq_true.1 z u mu) q
    have pu : args.any (mixed w.ev) = false → okW k = true := fun z => coins_iff.2 fun y my => by
      obtain ⟨x, mx, y', m', e⟩ := agg_from g2 y (g3.symm.subset my); obtain ⟨u, mu, r⟩ := ar x (sb x mx)
      exact (e ▸ coins_iff.1 (r.2.1 (Bool.eq_false_iff.2 (List.any_eq_false.1 z u mu))) y' m' :).imp_right fun o => by
        rw [g4]; exact mem_oksIn.2 ⟨List.mem_flatMap.2 ⟨x, mx, o⟩, List.mem_map_of_mem my⟩
    simp only [beq_self_eq_true, ite_true, Bool.true_and]
    refine ⟨(Bool.or_eq_true_iff.1 c1).imp pb fun z => pu (by simpa only [Bool.not_eq_true'] using z), fun z => pu (Bool.or_eq_false_iff.1 z).2, pb, fun z id q => ?_⟩
    exact .inl (mem_oksIn.1 (g4 ▸ q :)).2
  obtain ⟨e, d, e1, -, cs⟩ := (step_nx i s).cs
  have na : ∀ a b c d f g, e ≠ .agg a b c d f g := by
    rintro _ _ _ _ _ _ rfl
    obtain ⟨_, _, p, _, t⟩ := TwoOrders.step_said s; cases e1.symm.trans p
    cases m <;> first | exact ag ⟨_, _, _, _, rfl⟩ | cases t.kind
  have sub := cs.kc_sub
  rw [e1] at c ⊢; obtain ⟨c1, c⟩ := Bool.and_eq_true_iff.1 c
  have sa : seenAll roles (e :: w.ev) j = ((seenAll roles w.ev j).1 || pubE roles j e && !(seenAll roles w.ev j).2, (seenAll roles w.ev j).2) := by
    cases e <;> first | rfl | exact absurd rfl (na _ _ _ _ _ _)
  have mx : mixed (e :: w.ev) j = (mixed w.ev j || offE j e) := by cases e <;> first | rfl | exact absurd rfl (na _ _ _ _ _ _)
  have op : offE j e = true → pubE roles j e = true := fun z => by cases e <;> first | exact z | cases z
  rw [sa, mx]
  refine ⟨fun l => ?_, fun k a => ?_⟩
  · have np : pubE roles j e = false := Bool.eq_false_iff.2 fun z => Nat.not_lt.2 l (cs.pub z).1
    have := (h c j).1 (Nat.le_trans le.packs.length_le l)
    rw [this.1, this.2, np, Bool.eq_false_iff.2 fun z => nomatch np.symm.trans (op z)]; exact ⟨rfl, rfl⟩
  have fr : Fresh w e k → pubE roles j e = false := fun f =>
    let ⟨_, _, _, np⟩ := f.src.resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, z⟩ => na _ _ _ _ _ _ z; np _ _
  by_cases l : j < w.packs.length
  · obtain ⟨r1, r2, r3, r4⟩ := (h c j).2 k (bk k l a)
    refine ⟨r1.imp_left (·.trans sub), fun z => r2 (Bool.or_eq_false_iff.1 z).1, fun z => (Bool.or_eq_true_iff.1 z).elim (fun z => (r3 z).trans sub) fun z => ?_,
      fun z id q => (r4 z id q).imp_right (sub ·)⟩
    obtain ⟨z1, z2⟩ := Bool.and_eq_true_iff.1 z
    rcases (cs.pub z1).2 k a with ⟨-, f⟩ | f | f
    · exact fun id q => (r4 (by simpa only [Bool.not_eq_true'] using z2) id q).elim (f id · q) (sub ·)
    · rw [f]; exact oksIn_sub.trans sub
    · cases (fr f).symm.trans z1
  have z := (h c j).1 (Nat.le_of_not_lt l)
  rw [z.1, z.2]
  have lv := (List.getElem?_eq_some_iff.1 (pack?_iff.1 a)).1
  have nw : ∀ {x}, v.packs = w.packs ++ [x] → x = some k ∧ w.packs.length = j := fun p => by
    have : w.packs.length = j := by rw [p] at lv; simp at lv; omega
    subst this; exact ⟨Option.some.inj (List.getElem?_concat_length.symm.trans (p ▸ pack?_iff.1 a)), rfl⟩
  cases cs with
  | other _ _ _ p f _ _ t4 =>
    obtain ⟨_, d0, e2, -, -, D⟩ := step_did s
    cases e1.symm.trans e2
    replace D := D (Bool.and_eq_true_iff.1 c1).2
    change j < (sk v).packs.length at lv; change ∀ {x}, (sk v).packs = _ → _ at nw
    generalize sk v = sv at D lv nw
    cases D with
    | @prove _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ b1 b2 b3 _ b5 =>
      cases (nw rfl).1
      obtain ⟨y, b, b4⟩ := Option.map_eq_some_iff.1 b3
      obtain ⟨_, _, _, _, _, b, _⟩ := ChainCircuits.prove_inv (k := y.1) (st := y.2) _ _ _ b
      obtain ⟨id, b2⟩ := Option.isSome_iff_exists.1 b2
      have ap := plan_appr i b1 b2
      have ek := (Prod.mk.inj b4).1.symm.trans b
      have ok : okW k = true := coins_iff.2 (by erw [ek]; exact all_one (ap.2.2.imp_right fun o => b5 ▸ ap.1 ▸ o))
      exact ⟨.inr ok, fun _ => ok, nofun, fun _ z q => .inl (by
        erw [ek]; exact List.mem_singleton.2 ((Option.some.inj ((appr_mem (b5 ▸ q)).symm.trans b2)).trans ap.1.symm))⟩
    | agg => exact absurd rfl (na _ _ _ _ _ _)
    | offer => exact absurd rfl t4
    | serve o => obtain ⟨_, _, _, o⟩ := o k (nw rfl).1; cases o
    | _ => exact absurd lv l
  | offer _ _ p _ o =>
    obtain ⟨q, rfl⟩ := nw p; cases q
    replace o : k.oks ⊆ v.KC := by rw [o]; exact oksIn_sub.trans sub
    exact ⟨.inl o, fun z => absurd (show (w.packs.length == w.packs.length) = false from z) (by simp), fun _ => o, fun _ id q => .inr (o q)⟩
  | send _ _ p | fail _ _ _ _ p => exact absurd (p ▸ lv) l
  | mine _ _ g | forge _ _ g => exact absurd (g.2.2 ▸ lv) l
variable (accts roles w) in
structure One : Prop extends Criterion.One accts roles w where
  lox : lax roles w.ev = true → ∀ k, some k ∈ w.packs → k.oks ⊆ w.KC ∨ okW k = true
theorem one {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) : One accts roles w := by
  have : ∀ {ms x G}, Inv (symEnv accts roles lt) x G → Lo roles x → run (symEnv accts roles lt) x ms = some w → Lo roles w := fun {ms} => by
    induction ms with
    | nil => intro _ _ _ i h; cases h; exact i
    | cons m _ ih => intro x G k i h; obtain ⟨u, a, b⟩ := run_cons h; exact ih (step_ok k a).inv (lo_step k i a) b
  refine ⟨Criterion.one r, fun c k a => ?_⟩
  obtain ⟨j, a⟩ := List.mem_iff_getElem?.1 a
  exact ((this inv_start (fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, nofun⟩) r c j).2 k (pack?_iff.2 a)).1
section
variable (accts roles S w w') in
structure Half : Prop where
  ord : StrictTotal lt
  one : One accts roles w
  pk : ∀ k, some k ∈ w.packs → KSrt lt P k.pack ∨ ∃ k', some k' ∈ w'.packs ∧ k'.rel = k.rel ∧
    PR (C2 S) (dPack k.pack) (dPack k'.pack) ∧ C2 S (rw_ k.rel) (rw_ k.rel)
  off : ∀ u k, w.ev.any (offE u) = true → w.pack? u = some k → ∃ k', some k' ∈ w'.packs ∧ k'.rel = k.rel ∧
    PR (C2 S) (dPack k.pack) (dPack k'.pack) ∧ C2 S (rw_ k.rel) (rw_ k.rel)
  kc : lax roles w.ev = true → ∀ (h : Hd Term) y, h.coin % 2 ≠ 0 → h.m (symOps lt) P ∈ w.KC → C2 S (h.m (symOps lt) P) y → y ∈ w'.KC
variable (accts roles S w w') in
structure Strong : Prop where
  tw : Tw accts roles S w w'
  t : w.t = w'.t
  len : w.nodes.length = w'.nodes.length
  nodes : ∀ (i : Nat) n n', w.nodes[i]? = some n → w'.nodes[i]? = some n' → NdR S n n'
  a : Half accts roles S w w'
  b : Half accts roles (flip S) w' w
variable (h : Strong accts roles S w w')
include h
theorem Strong.symm : Strong accts roles (flip S) w' w :=
  ⟨h.tw.symm, h.t.symm, h.len.symm, fun i n n' a b => let ⟨x, y, z, k, l⟩ := h.nodes i n' n b a; ⟨x.symm, y.symm, z.c2flip, k.c2flip, l.symm⟩, h.b, h.a⟩
theorem Strong.pack1 {k k'} (b : some k' ∈ w'.packs) (r : C2 S (rw_ k.rel) (rw_ k'.rel)) (a : some k ∈ w.packs) :
    KSrt lt P k.pack ∨ PR (C2 S) (dPack k.pack) (dPack k'.pack) := (h.a.pk k a).imp_right fun ⟨y, m, e, p, c⟩ => by
  have := (h.tw.u _ _ _ _ r c).1 rfl
  rw [← (h.b.one.rel k' b).2 y m (by injection this; omega)]; exact p
theorem Strong.pins : ∀ {ks : List (PackRec (KC P two R lt))} {ks' : List (PackRec (KC P two R lt'))}, (∀ k ∈ ks, some k ∈ w.packs) → (∀ k ∈ ks', some k ∈ w'.packs) →
    PR (C2 S) ((Doc.list (ks.map fun k => .w (rw_ k.rel))).wire lt) ((Doc.list (ks'.map fun k => .w (rw_ k.rel))).wire lt') →
    LR (fun a b : Pack Term => PR (C2 S) (dPack a) (dPack b) ∨ KSrt lt P a ∧ KSrt lt' P b) (ks.map (·.pack)) (ks'.map (·.pack))
  | [], [], _, _, _ => lr_nil
  | k :: _, k' :: _, a, b, .cons (.w r) x => by
    refine lr_cons.2 ⟨?_, Strong.pins (fun k m => a k (.tail _ m)) (fun k m => b k (.tail _ m)) x⟩
    rcases h.pack1 (b k' (.head _)) r (a k (.head _)) with e | e
    · exact (h.symm.pack1 (a k (.head _)) r.flip (b k' (.head _))).symm.imp (·.c2flip) (⟨e, ·⟩)
    · exact .inl e
theorem Strong.apply {tip : Nat} {n s} {b : Blk (W2 S)} (a : w.nodes[tip]? = some n) (e : apply (symOps lt) P (hGap P two R) n.st (mapBlk W2.l b) = .ok s) :
    ∃ n' s', w'.nodes[tip]? = some n' ∧ NdR S n n' ∧ apply (symOps lt') P (hGap P two R) n'.st (mapBlk W2.r b) = .ok s' ∧
      PR (C2 S) (dS P two R s) (dS P two R s') := by
  have a' := List.getElem?_eq_getElem (h.len ▸ (List.getElem?_eq_some_iff.1 a).1)
  have r := h.nodes _ _ _ a a'
  obtain ⟨y, e1, e2⟩ := lift_st h.tw.u r.2.2.1
  have x := apply_nat (P := P) (oh_l h.tw.u lt) two R y b []; have x' := apply_nat (P := P) (oh_r h.tw.u h.tw.o) two R y b []
  erw [← e1] at x; erw [← e2] at x'
  cases k : ChainCircuits.apply (ops2 lt) P (hGap P two R) y b [] <;> rw [k] at x x' <;> cases e.symm.trans x
  exact ⟨_, _, a', r, x', pr_st _⟩
theorem Strong.id (y : Body (W2 S)) : C2 S ((mapB W2.l y).m (symOps lt) P) ((mapB W2.r y).m (symOps lt') P) := by
  rw [m_nat (oh_l h.tw.u lt), m_nat (oh_r h.tw.u h.tw.o)]; exact (y.m (ops2 lt) P).2
theorem Strong.hd {a b} (p : PR (C2 S) (dHd a) (dHd b)) : a.coin = b.coin ∧ C2 S (a.m (symOps lt) P) (b.m (symOps lt') P) := by
  have z : PR (C2 S) (.w (.num 0)) (.w (.num 0)) := .w (.num 0)
  obtain ⟨y, e, e'⟩ := lift_pack h.tw.u (x := [(⟨a, 0, [], 0, .num 0⟩, 0, .num 0)]) (x' := [(⟨b, 0, [], 0, .num 0⟩, 0, .num 0)])
    (.set (.cons (.cons (.cons p (.cons (.n _) (.cons (.n _) (.cons z (.cons .nil .nil))))) (.cons (.n _) (.cons z .nil))) .nil))
  cases y with | nil => cases e | cons y =>
  rw [show a = _ from congrArg (·.1.toHd) (List.cons.inj e).1, show b = _ from congrArg (·.1.toHd) (List.cons.inj e').1]
  exact ⟨rfl, h.id y.1⟩
theorem Strong.coins (c : lax roles w.ev = true) {k : Pack (W2 S)} (a : coinsOk (c := KC P two R lt) w.KC ((k.map (mapE W2.l)).map (·.1)) = true) :
    coinsOk (c := KC P two R lt') w'.KC ((k.map (mapE W2.r)).map (·.1)) = true := coins_iff.2 (List.forall_mem_map.2 fun y m =>
  (Classical.em _).imp_right fun n => h.a.kc c _ _ n ((coins_iff.1 a _ (List.mem_map_of_mem m)).resolve_left n) (h.id y.1))
omit h in
theorem flat_blk {A B} (f : A → B) (b : Blk A) : (mapBlk f b).flatten = b.flatten.map (mapE f) := List.map_flatten.symm
/-- a block goes over, given its approvals and proofs on the other side -/
theorem Strong.acc' (on : ∀ c, P.off c = false) {tip b b' tab tab' oks oks' n s} (p : PR (C2 S) (dl dPack b) (dl dPack b'))
    (a : Acc w tip b oks tab n s) (b2 : coinsOk (c := KC P two R lt') oks' (b'.flatten.map (·.1)) = true) (ap : ∀ id ∈ oks', Ap w' id)
    (b4 : (restrict (c := KC P two R lt') tab' (b'.flatMap (Pack.facts (symOps lt') P))).isSome = true) : ∃ n' s', Acc w' tip b' oks' tab' n' s' := by
  obtain ⟨b, rfl, rfl⟩ := lift_blk h.tw.u p
  obtain ⟨a1, -, a3, -, a5⟩ := a
  obtain ⟨n', s', b1, nr, b3, -⟩ := h.apply a1 a3
  refine ⟨n', s', b1, b2, b3, b4, ?_⟩
  rw [flat_blk] at a5 b2 ⊢
  erw [List.map_map, List.map_map] at a5 ⊢
  refine ext_tw nr.1 nr.2.1 (by exact fun _ => ⟨rfl, rfl, rfl⟩) (fun y m => ?_) a5
  refine (coins_iff.1 b2 _ (List.mem_map_of_mem m)).elim .inl fun k => ?_
  obtain ⟨g, e, k⟩ := ap _ k
  rw [(m_inj on e).1, (m_inj on e).2] at k; exact k
theorem Strong.acc (on : ∀ c, P.off c = false) (c : lax roles w.ev = true) {tip b b' tab tab' n s} (p : PR (C2 S) (dl dPack b) (dl dPack b'))
    (r : TabRel S tab tab') (a : Acc w tip b w.KC tab n s) : ∃ n' s', Acc w' tip b' w'.KC tab' n' s' := by
  refine h.acc' on p a ?_ h.b.one.kc ?_ <;> obtain ⟨b, rfl, rfl⟩ := lift_blk h.tw.u p
  · exact flat_blk W2.r b ▸ h.coins c (flat_blk W2.l b ▸ a.2.1)
  have fa : ∀ {l f}, OH (ops2 lt) (symOps l) f → (mapBlk f b).flatMap (Pack.facts (symOps l) P) = (b.flatMap (Pack.facts (ops2 lt) P)).map (mapF f) :=
    fun o => by simp only [mapBlk, List.flatMap_map, List.map_flatMap, pfacts_nat o]
  obtain ⟨_, a4⟩ := Option.isSome_iff_exists.1 a.2.2.2.1
  exact Option.isSome_iff_exists.2 (fa (oh_r h.tw.u h.tw.o) ▸ r.restrict (fa (oh_l h.tw.u lt) ▸ a4))
variable {m m' e e' d d'} (cs : Cs (symEnv accts roles lt) w v m e d) (cs' : Cs (symEnv accts roles lt') w' v' m' e' d')
  (pi : PR (C2 S) m.input m'.input) (pd : PR (C2 S) (d.wire lt) (d'.wire lt'))
include cs cs' pi pd
theorem Strong.blk (g : Big .blk d) : ∃ (b : Blk (W2 S)) (n : _) (s : _) (n' : _) (s' : _), Grown w v (mapBlk W2.l b) n s ∧ Grown w' v' (mapBlk W2.r b) n' s' ∧ NdR S n n' ∧
    PR (C2 S) (dS P two R s) (dS P two R s') := by
  obtain ⟨tip, b, _, _, n, s, _, _, a, gr, rfl, k⟩ := cs.blk g
  obtain ⟨tip', b', _, _, n', s', _, _, a', gr', rfl, k'⟩ := cs'.blk ((unwire pd).big g)
  have .cons p0 (.cons p1 (.cons p2 _)) := pd
  cases Int.natCast_inj.1 (Doc.n.inj (pr_iff.1 p0).1)
  have p : PR (C2 S) (dl dPack b) (dl dPack b') := by
    rcases k with ⟨_, rfl⟩ | ⟨t, _, x, rfl, rfl⟩ <;> rcases k' with ⟨_, rfl⟩ | ⟨t', _, x', rfl, rfl⟩
    · have .cons _ (.cons _ (.cons (.set p) _)) := pi; exact p
    · cases pi.mtag.trans t'
    · cases pi.mtag.symm.trans t
    · exact blk_pins h.tw.u h.a.ord h.b.ord h.tw.o (h.pins x x' p1) p2
  obtain ⟨b, rfl, rfl⟩ := lift_blk h.tw.u p
  obtain ⟨_, _, b1, nr, b3, p⟩ := h.apply a.1 a.2.2.1
  cases a'.1.symm.trans b1; cases a'.2.2.1.symm.trans b3
  exact ⟨b, _, _, _, _, gr, gr', nr, p⟩
theorem Strong.half (on : ∀ c, P.off c = false) (o : One accts roles v) (ev : v.ev = e :: w.ev) (le : w.packs <+: v.packs) : Half accts roles S v v' := by
  obtain ⟨x, pk, fr⟩ := cs.packs; obtain ⟨x', pk', -⟩ := cs'.packs
  have nw : ∀ k, some k ∈ v.packs → mtag m = 4 → k.rel = w.t → ∃ k', some k' ∈ v'.packs ∧ k'.rel = k.rel ∧
      PR (C2 S) (dPack k.pack) (dPack k'.pack) ∧ C2 S (rw_ k.rel) (rw_ k.rel) := fun k a t rl => by
    obtain ⟨y, _, _, rfl, -, p, r, -, rfl⟩ := cs.off (.inl t)
    obtain ⟨y', _, _, rfl, -, p', r', -, rfl⟩ := cs'.off (.inl (pi.mtag.symm.trans t))
    have .cons _ (.cons p1 _) := pi; have .cons (.w p2) _ := pd
    rw [(o.rel y (p ▸ List.mem_append_right _ (.head _))).2 k a (rl.trans r.symm), rl]
    exact ⟨y', p' ▸ List.mem_append_right _ (.head _), r'.trans h.t.symm, p1, by rw [← h.t] at p2; exact p2⟩
  refine ⟨h.a.ord, o, fun k a => ((pk k).1 a).elim (fun a => (h.a.pk k a).imp_right fun ⟨y, q, r⟩ => ⟨y, (pk' y).2 (.inl q), r⟩) fun q =>
    (fr k q).imp (fun f => let ⟨l, e⟩ := f.srt; e ▸ ksrt_sort h.a.ord l) fun ⟨t, rl, _⟩ => nw k a t rl, fun u k q a => ?_, fun c g y od q r => ?_⟩
  · rw [ev, List.any_cons, Bool.or_eq_true] at q
    rcases q with q | q
    · obtain ⟨y, _, _, rfl, rfl, p, r, -⟩ := cs.off (.inr (by cases e <;> first | exact ⟨_, _, rfl⟩ | cases q))
      cases beq_iff_eq.1 q; cases (p ▸ pack?_iff.1 a).symm.trans List.getElem?_concat_length
      exact nw _ (pack?_mem a) rfl r
    · obtain ⟨z, q1, q2⟩ := List.any_eq_true.1 q
      have b := List.getElem?_eq_getElem (h.a.one.pub u (List.any_eq_true.2 ⟨z, q1, by cases z <;> first | exact q2 | cases q2⟩)).1
      exact let ⟨y, q, r⟩ := h.a.off u k q (pack?_iff.2 (b.trans ((pre_get le b).symm.trans (pack?_iff.1 a)))); ⟨y, (pk' y).2 (.inl q), r⟩
  rw [ev] at c; replace c := (Bool.and_eq_true_iff.1 c).2
  have old := fun q => cs'.kc_sub (h.a.kc c g y od q r)
  by_cases b : Big .blk d
  · obtain ⟨b, _, _, _, _, g1, g2, -⟩ := h.blk cs cs' pi pd b
    refine (List.mem_append.1 (g1.2.1 ▸ q)).elim (fun q => g2.2.1 ▸ List.mem_append_left _ ?_) old
    rw [flat_blk, ids, List.map_map] at q ⊢
    obtain ⟨z, q, k⟩ := List.mem_map.1 q
    exact List.mem_map.2 ⟨z, q, (h.tw.u _ _ _ _ (h.id z.1) r).1 k⟩
  by_cases s : Big .snd d
  · obtain ⟨k, _, _, a, g1, rfl⟩ := cs.snd s
    obtain ⟨k', _, _, a', g2, rfl⟩ := cs'.snd ((unwire pd).big s)
    refine (List.mem_append.1 (g1 ▸ q)).elim (fun q => ?_) old
    obtain ⟨q, ok⟩ := List.mem_filter.1 q
    refine (h.a.one.lox c k a).elim (fun sub => old (sub (List.contains_iff_mem.1 ok))) fun (co : coinsOk (c := KC P two R lt) k.oks (List.map (·.1) k.pack) = true) => g2 ▸ List.mem_append_left _ ?_
    have .cons _ (.cons p0 (.cons _ (.cons (.set φ p1 p2) _))) := unwire pd
    have co' := Doc.n.inj (pr_iff.1 (p0.pr trivial)).1
    obtain ⟨z, q, k⟩ := List.mem_map.1 q
    obtain ⟨z, rfl, e⟩ := lift_ent h.tw.u ((p2 _ (mem_ents.2 q)).pr (flat_ent _))
    have q' := mem_ents.1 (e ▸ p1 _ (mem_ents.2 q))
    cases (h.tw.u _ _ _ _ (h.id z.1) r).1 k
    erw [co] at co'
    have od' : z.1.coin % 2 ≠ 0 := by rw [← (m_inj on k).1] at od; exact od
    have co2 : coinsOk (c := KC P two R lt') k'.oks (List.map (·.1) k'.pack) = true :=
      Classical.byContradiction fun n => nomatch co'.trans (ite_eq_right n)
    exact List.mem_filter.2 ⟨List.mem_map.2 ⟨_, q', rfl⟩, List.contains_iff_mem.2 ((coins_iff.1 co2 _ q').resolve_left od')⟩
  have kc' := (cs'.small fun q => b ((unwire pd.c2flip).big q)).2 fun q => s ((unwire pd.c2flip).big q)
  cases (cs.small b).2 s with
  | same k => exact old (k ▸ q)
  | press a _ k =>
    refine (List.mem_append.1 (k ▸ q)).elim (fun q => ?_) old
    have bg := (unwire pd).big .prs
    cases kc' with
    | same _ _ n => exact absurd bg n
    | plan => cases bg
    | press a' _ k' =>
      have .cons _ (.cons p0 (.cons (.cons p1 _) _)) := pi
      cases Int.natCast_inj.1 (Doc.n.inj (pr_iff.1 p0).1)
      erw [k', (dev_id a').2, (dev_id a').1, ← (h.hd p1).1]; rw [(dev_id a).2, (dev_id a).1] at q
      split at q
      · next z => exact List.mem_append_left _ ((ite_eq_left z).symm ▸ List.mem_singleton.2 ((h.tw.u _ _ _ _ r (h.hd p1).2).1 (List.mem_singleton.1 q)))
      · cases q
  | plan a _ k =>
    refine (List.mem_append.1 (k ▸ q)).elim (fun q => ?_) old
    have bg := (unwire pd).big .pln
    cases kc' with
    | same _ n => exact absurd bg n
    | press => cases bg
    | @plan _ z a' _ k' =>
      have .cons p0 (.cons (.cons _ (.cons (.cons p1 _) _)) _) := unwire pd
      have p0 := Doc.n.inj (pr_iff.1 (p0.pr trivial)).1
      have p1 := h.hd (p1.pr (flat_ent (⟨_, 0, [], 0, .num 0⟩, 0, .num 0)).1.1)
      obtain ⟨_, i⟩ := h.a.one.inv; obtain ⟨_, i'⟩ := h.b.one.inv
      have e := (plan_appr i a (appr_mem q)).1
      rw [appr_mem q] at p0
      cases t : z.txid with
      | none => rw [t] at p0; cases p0
      | some id =>
        obtain ⟨e', -, g⟩ := plan_appr i' a' t
        rw [← p1.1, (m_inj on e).1, ← e', (h.tw.u _ _ _ _ p1.2 r).1 e] at g
        exact k' ▸ List.mem_append_left _ (g.resolve_left od)
theorem Strong.next (on : ∀ c, P.off c = false) (tw : Tw accts roles S v v') (o : One accts roles v) (o' : One accts roles v') (t : v.t = v'.t)
    (ev : v.ev = e :: w.ev) (ev' : v'.ev = e' :: w'.ev) (le : Le w v) (le' : Le w' v') : Strong accts roles S v v' := by
  suffices k : v.nodes.length = v'.nodes.length ∧ ∀ (i : Nat) n n', v.nodes[i]? = some n → v'.nodes[i]? = some n' → NdR S n n' from
    ⟨tw, t, k.1, k.2, h.half cs cs' pi pd on o ev le.packs, h.symm.half cs' cs pi.c2flip pd.c2flip on o' ev' le'.packs⟩
  by_cases b : Big .blk d
  · obtain ⟨b, _, _, _, _, ⟨⟨x, e1, e2, e3, e4⟩, -⟩, ⟨⟨x', f1, f2, f3, f4⟩, -⟩, nr, p⟩ := h.blk cs cs' pi pd b
    refine snoc2 e1 f1 h.len h.nodes ⟨by rw [e2.1, f2.1]; exact congrArg (· + 1) nr.1, ?_, e3 ▸ f3 ▸ p,
      e2.1 ▸ f2.1 ▸ .cons (by rw [n_blk, n_blk]; exact pr_dmap _) nr.2.2.2.1, e2.2.trans ((congr (congrArg _ h.len) nr.2.2.2.2).trans f2.2.symm)⟩
    replace e4 := congrArg (List.map (·.ext.coin)) e4; replace f4 := congrArg (List.map (·.ext.coin)) f4
    simp only [flat_blk, List.map_map, List.map_append] at e4 f4
    exact e4.trans ((congrArg (· ++ _) nr.2.1).trans f4.symm)
  · rw [(cs.small b).1, (cs'.small fun q => b ((unwire pd.c2flip).big q)).1]; exact ⟨h.len, h.nodes⟩
end
variable (roles S w w') in
structure Weak (A : Prop) : Prop where
  got : PR (C2 S) (dl dNote w.got) (dl dNote w'.got)
  hk : A → ∃ z : List (W2 S), w.hkeys = z.map W2.l ∧ w'.hkeys = z.map W2.r ∧ z.eraseDups = z
  evs : lax roles w.ev = true → lax roles w'.ev = true → w.ev.reverse.length = w'.ev.reverse.length ∧
    ∀ (k : Nat) e e', w.ev.reverse[k]? = some e → w'.ev.reverse[k]? = some e' → EvR S w w' e e'
theorem got_cases (m : Move (KC P two R lt)) : (∃ n t, mtag m = 5 ∧ gotOf m = [n] ∧ m.input = .tup 5 [t, dNote n]) ∨ mtag m ≠ 5 ∧ gotOf m = [] := by
  cases m with | deliver => exact .inl ⟨_, _, rfl, rfl, rfl⟩ | _ => exact .inr ⟨nofun, rfl⟩
variable (on : ∀ c, P.off c = false) (hv : P.vt = .empty)
include on hv
theorem Strong.verdict (h : Strong accts roles S w w') (c : lax roles w.ev = true) {m m' d d' b p t vs fs b' p' t' vs' fs' ok'}
    (cs : Cs (symEnv accts roles lt) w v m (.block b p t vs fs false true) d) (cs' : Cs (symEnv accts roles lt') w' v' m' (.block b' p' t' vs' fs' false ok') d')
    (pi : PR (C2 S) m.input m'.input) : ok' = true := by
  obtain ⟨_, _, _, _, rfl, r, a⟩ := cs.verdict rfl; obtain ⟨_, _, _, _, rfl, r', a'⟩ := cs'.verdict rfl
  have .cons _ (.cons p0 (.cons (.set p1) (.cons p2 _))) := pi
  cases Int.natCast_inj.1 (Doc.n.inj (pr_iff.1 p0).1)
  obtain ⟨_, q, tr⟩ := h.tw.steps hv p2 h.tw.kf h.tw.b.good r
  cases r'.symm.trans q
  exact let ⟨_, _, a⟩ := a.1 rfl; a'.2 (h.acc on c p1 tr a)
theorem Weak.next {A A' m m'} (k : Weak roles S w w' A) (h : Strong accts roles S w w') (x : Nx (symEnv accts roles lt) w v m) (x' : Nx (symEnv accts roles lt') w' v' m')
    (le : Le w v) (le' : Le w' v') (pi : PR (C2 S) m.input m'.input) (a : A' → A ∧ Acs accts roles m m') : Weak roles S v v' A' := by
  refine ⟨?_, fun q => ?_, fun c c' => ?_⟩
  · rw [x.got, x'.got]; unfold dl; erw [List.map_append, List.map_append]; refine PR.app ?_ k.got
    rcases got_cases m with ⟨_, _, t, e, i⟩ | ⟨t, e⟩ <;> rcases got_cases m' with ⟨_, _, t', e', i'⟩ | ⟨t', e'⟩ <;> rw [e, e']
    · erw [i, i'] at pi; have .cons _ (.cons _ p) := pi; exact p
    · exact absurd (pi.mtag.symm.trans t) t'
    · exact absurd (pi.mtag.trans t') t
    · exact .nil
  · obtain ⟨z, e, e', i⟩ := k.hk (a q).1
    have ml := fun l => ed_map (oh_l h.tw.u lt).inj _ l (Nat.lt_succ_self _); have mr := fun l => ed_map (oh_r h.tw.u h.tw.o).inj _ l (Nat.lt_succ_self _)
    obtain ⟨y, f, f'⟩ : ∃ y : List (W2 S), keysOf (symEnv accts roles lt) m = y.map W2.l ∧ keysOf (symEnv accts roles lt') m' = y.map W2.r := by
      have ac := (a q).2; have u := pi.up h.tw.u
      unfold keysOf
      by_cases g : mtag m = 0
      · erw [ite_eq_left g, ite_eq_left (pi.mtag.symm.trans g)]
        unfold Acs at ac; erw [← u.2] at ac ⊢; generalize dmap (up S) m.input = D at u ac ⊢; erw [← u.1] at ac ⊢
        simp only [words_dmap, List.filter_map, List.zip_map'] at ac ⊢
        exact ⟨_, rfl, congrArg _ (List.filter_congr fun y q => (ac _ (List.mem_map_of_mem q)).symm)⟩
      · exact ⟨[], ite_eq_right g, ite_eq_right fun q => g (pi.mtag.trans q)⟩
    refine ⟨(z ++ y).eraseDups, ?_, ?_, (ml _).2⟩
    · rw [← (ml _).1, List.map_append, ← f, ← e]; exact x.hkeys.elim id fun g => by rw [g.1, g.2, List.append_nil, e, (ml _).1, i]
    · rw [← (mr _).1, List.map_append, ← f', ← e']; exact x'.hkeys.elim id fun g => by rw [g.1, g.2, List.append_nil, e', (mr _).1, i]
  · obtain ⟨e, d, ev, -, cs⟩ := x.cs; obtain ⟨e', d', ev', -, cs'⟩ := x'.cs
    erw [ev] at c; erw [ev'] at c'
    replace c := (Bool.and_eq_true_iff.1 c).2; replace c' := (Bool.and_eq_true_iff.1 c').2
    refine snoc2 (ev ▸ List.reverse_cons) (ev' ▸ List.reverse_cons) (k.evs c c').1 (fun i a b p q => ((k.evs c c').2 i a b p q).imp_left
      fun g _ _ _ _ s t => let ⟨y, y', g1, g2, g3⟩ := g _ _ _ _ s t; ⟨y, y', pack?_iff.2 (pre_get le.packs (pack?_iff.1 g1)),
        pack?_iff.2 (pre_get le'.packs (pack?_iff.1 g2)), g3⟩) ⟨fun _ _ _ _ s t => ?_, ?_⟩
    · obtain ⟨y, _, _, rfl, rfl, p, -, o, -⟩ := cs.off (.inr ⟨_, _, s⟩); obtain ⟨y', _, _, rfl, rfl, p', -, o', -⟩ := cs'.off (.inr ⟨_, _, t⟩)
      cases s; cases t
      have .cons _ (.cons p1 _) := pi
      refine ⟨y, y', pack?_iff.2 (p ▸ List.getElem?_concat_length), pack?_iff.2 (p' ▸ List.getElem?_concat_length), Bool.eq_iff_iff.2 ⟨?_, ?_⟩, fun hd z od m r => ?_⟩
      rotate_right
      · rw [o] at m; rw [o']; obtain ⟨m1, m2⟩ := mem_oksIn.1 m; refine mem_oksIn.2 ⟨h.a.kc c hd z od m1 r, ?_⟩
        obtain ⟨e, me, ee⟩ := List.mem_map.1 m2; obtain ⟨i, me⟩ := List.mem_iff_getElem?.1 me; obtain ⟨e', me', re⟩ := (pr_pack.1 p1).get me
        exact List.mem_map.2 ⟨e', List.mem_of_getElem? me', (h.tw.u _ _ _ _ re.hd.m r).1 ee⟩
      all_goals (unfold okW; rw [o, o']; erw [coins_in, coins_in])
      · obtain ⟨_, a, b⟩ := lift_pack h.tw.u p1; rw [a, b]; exact h.coins c
      · obtain ⟨_, a, b⟩ := lift_pack h.tw.u.flip p1.c2flip; rw [a, b]; exact h.symm.coins c'
    · rintro _ _ _ _ _ ok _ _ _ _ _ ok' rfl rfl
      exact Bool.eq_iff_iff.2 ⟨fun q => h.verdict on hv c (q ▸ cs) cs' pi, fun q => h.symm.verdict on hv c' (q ▸ cs') cs pi.c2flip⟩
theorem both (u : BiU S) (o : OrdPair lt lt' (C2 S)) (t : StrictTotal lt) (t' : StrictTotal lt') : ∀ n {ms ms'} {w : World (KC P two R lt)} {w' : World (KC P two R lt')},
    ms.length = n → run (symEnv accts roles lt) (World.start _) ms = some w → run (symEnv accts roles lt') (World.start _) ms' = some w' →
    noDisk w.ev.reverse = true → noDisk w'.ev.reverse = true → PR (C2 S) (.list (ms.map Move.input)) (.list (ms'.map Move.input)) →
    PR (C2 S) (.list (w.view.tail.map (·.wire lt))) (.list (w'.view.tail.map (·.wire lt'))) →
    Weak roles S w w' (∀ y ∈ ms.zip ms', Acs accts roles y.1 y.2) ∧ (w.view.length = n ∧ w'.view.length = n) ∧
    (∃ x x', Strong accts roles S x x' ∧ Le x w ∧ Le x' w' ∧ x.ev = w.ev.tail) ∧
    (PR (C2 S) (.list (w.view.map (·.wire lt))) (.list (w'.view.map (·.wire lt'))) → Strong accts roles S w w') := by
  intro n
  induction n <;> intro ms ms' w w' l r r' nd nd' pi pv <;> have ln := pi.len <;> rw [List.length_map, List.length_map] at ln <;>
    have tw := tw_of (sane (hv ▸ rfl) r nd) (sane (hv ▸ rfl) r' nd') u o
  · cases List.length_eq_zero_iff.1 (ln.symm.trans l); cases List.length_eq_zero_iff.1 l
    have a := one r; have a' := one r'
    cases r; cases r'
    have s : Strong accts roles S (World.start (KC P two R lt)) (World.start (KC P two R lt')) := by
      refine ⟨tw .nil, rfl, rfl, fun _ _ _ x y => ?_, ⟨t, a, nofun, nofun, fun _ _ _ _ => nofun⟩, ⟨t', a', nofun, nofun, fun _ _ _ _ => nofun⟩⟩
      cases List.mem_singleton.1 (List.mem_of_getElem? x); cases List.mem_singleton.1 (List.mem_of_getElem? y)
      refine ⟨rfl, rfl, ?_, .nil, rfl⟩
      have := pr_st (P := P) (two := two) (R := R) (S := S) (arch (ops2 lt) P (hGap P two R) []).st
      have e1 : _ = mapSt W2.l (mapWin W2.l) _ := congrArg Arch.st (arch_nat (P := P) (oh_l u lt) two R [])
      have e2 : _ = mapSt W2.r (mapWin W2.r) _ := congrArg Arch.st (arch_nat (P := P) (oh_r u o) two R [])
      erw [← e1, ← e2] at this
      exact this
    exact ⟨⟨.nil, fun _ => ⟨[], rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, fun _ _ _ q => nomatch List.mem_of_getElem? q⟩⟩, ⟨rfl, rfl⟩, ⟨_, _, s, .refl _, .refl _, rfl⟩, fun _ => s⟩
  rename_i n ih
  have sn : ∀ {α : Type} {l : List α}, l.length = n + 1 → ∃ (a : List α) (b : α), l = a ++ [b] ∧ a.length = n := fun {_ l} e => by
    rcases l.eq_nil_or_concat with rfl | ⟨a, b, rfl⟩
    · cases e
    · exact ⟨a, b, by simp, by simpa using e⟩
  obtain ⟨ms', m', rfl, l2⟩ := sn (ln.symm.trans l); obtain ⟨ms, m, rfl, l1⟩ := sn l
  rw [List.map_append, List.map_append] at pi
  obtain ⟨x, r0, s⟩ := run_split r; obtain ⟨x', r0', s'⟩ := run_split r'
  obtain ⟨_, s, e⟩ := run_cons s; cases e; obtain ⟨_, s', e⟩ := run_cons s'; cases e
  have le := (step_ok (run_inv r0) s).le; have le' := (step_ok (run_inv r0') s').le
  have nx := step_nx (run_inv r0) s; have nx' := step_nx (run_inv r0') s'
  obtain ⟨e, d, ev, vw, cs⟩ := nx.cs; obtain ⟨e', d', ev', vw', cs'⟩ := nx'.cs
  have sub : ∀ {a b : List Ev}, a <:+ b → noDisk b.reverse = true → noDisk a.reverse = true := fun q k =>
    List.all_eq_true.2 fun y m => List.all_eq_true.1 k y (List.mem_reverse.2 (q.subset (List.mem_reverse.1 m)))
  erw [vw, vw'] at pv
  obtain ⟨wk, ⟨l0, l0'⟩, -, st⟩ := ih l1 r0 r0' (sub le.ev nd) (sub le'.ev nd') pi.init (by
    change PR _ (.list (x.view.map _)) (.list (x'.view.map _)) at pv
    generalize x.view = a at pv; generalize x'.view = b at pv
    cases a <;> cases b <;> cases pv <;> first | assumption | exact .nil)
  replace st := st pv
  refine ⟨wk.next on hv st nx nx' le le' pi.last fun q => ?_, ⟨(congrArg List.length vw).trans (congrArg (· + 1) l0), (congrArg List.length vw').trans (congrArg (· + 1) l0')⟩,
    ⟨x, x', st, le, le', (congrArg List.tail ev).symm⟩, fun q => ?_⟩
  · rw [List.zip_append (l1.trans l2.symm)] at q; exact ⟨fun y m => q y (List.mem_append_left _ m), q (m, m') (List.mem_append_right _ (.head _))⟩
  · have tw := tw q
    erw [vw, vw'] at q
    have .cons pd _ := q
    exact st.next cs cs' pi.last pd on tw (one r) (one r') (nx.t.trans ((congrArg (· + 1) st.t).trans nx'.t.symm)) ev ev' le le'
/-- For runs without a stolen disk that are lax: every event passes pe, and strangers mix offers only with packs the roles have seen whole (needed for the last two fields). -/
theorem pub_K (p q : KP P two R accts roles) (np : noDisk p.x = true) (nq : noDisk q.x = true) (cp : lax roles p.w.ev = true) (cq : lax roles q.w.ev = true)
    (e : OEq p.lt q.lt (p.seen 1) (q.seen 1)) : Pub p q (C2 (Z (p.seen 1) (q.seen 1))) ∧ PubOrd p q (C2 (Z (p.seen 1) (q.seen 1))) := by
  obtain ⟨_, u, o⟩ := oeq_iff.1 e
  have .cons pi pv := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  generalize Z (p.seen 1) (q.seen 1) = S at u o pi pv ⊢
  rw [List.append_nil, List.append_nil] at pi; rw [List.drop_one, List.drop_one] at pv
  obtain ⟨wk, ⟨l, l'⟩, ⟨x, x', st, le, le', ev⟩, -⟩ := both on hv u o p.ord q.ord _ rfl p.ok q.ok np nq pi pv
  have evs := (wk.evs cp cq).2
  have tl : ∀ {α : Type} {l : List α} {k : Nat}, k + 1 < l.length → l.reverse[k]? = l.tail.reverse[k]? := fun {_ l k} h => by
    cases l; cases h; rw [List.reverse_cons, List.getElem?_append_left (by simpa using h)]; rfl
  have old : ∀ {an n n'}, (an = 0 ∨ ∃ j, j + 1 < p.ms.length ∧ ∃ par ep vs fs hon, p.x[j]? = some (.block an par ep vs fs hon true)) →
      p.w.nodes[an]? = some n → q.w.nodes[an]? = some n' → NdR S n n' := fun {an n n'} h a a' => by
    have lt : an < x.nodes.length := by
      rcases h with rfl | ⟨j, h, _, _, _, _, _, b⟩
      · exact st.a.one.blk.1
      · rw [Play.x, tl (by rw [(one p.ok).len.1, l]; exact h), ← ev] at b
        exact st.a.one.blk.2 _ _ _ _ _ _ (List.mem_reverse.1 (List.mem_of_getElem? b))
    have b := List.getElem?_eq_getElem lt; have b' := List.getElem?_eq_getElem (st.len ▸ lt)
    cases a.symm.trans (pre_get le.nodes b); cases a'.symm.trans (pre_get le'.nodes b')
    exact st.nodes _ _ _ b b'
  refine ⟨?_, o, fun _ _ e => (m_inj on e).1, fun an n n' h a a' => ?_, fun k _ _ y _ _ y' s t a a' => ?_⟩
  rotate_left
  · obtain ⟨-, -, -, s, -⟩ := old (h.imp_right fun ⟨j, l, r⟩ => ⟨j, by omega, r⟩) a a'
    obtain ⟨ch, e1, e2⟩ : ∃ ch : List (Blk (W2 S)), n.chain = ch.map (mapBlk W2.l) ∧ n'.chain = ch.map (mapBlk W2.r) :=
      (pr_dl.1 s).ind (M := fun a b => ∃ ch : List (Blk (W2 S)), a = ch.map (mapBlk W2.l) ∧ b = ch.map (mapBlk W2.r)) ⟨[], rfl, rfl⟩
        fun _ _ _ _ r _ ⟨ch, i, j⟩ => let ⟨y, i', j'⟩ := lift_blk u r; ⟨y :: ch, by rw [i, i']; rfl, by rw [j, j']; rfl⟩
    unfold arOf; erw [e1, e2, arch_nat (oh_l u p.lt), arch_nat (oh_r u o)]
    refine ⟨by simp [mapAr], fun j b b' s t => ?_⟩
    simp only [mapAr, List.getElem?_map] at s t
    obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 s; obtain ⟨_, g', rfl⟩ := Option.map_eq_some_iff.1 t; cases g.symm.trans g'
    rw [show (mapAn W2.l z).word (symOps p.lt) P = _ from (ancOf_hom (oh_l u p.lt).hom P ..).symm,
      show (mapAn W2.r z).word (symOps q.lt) P = _ from (ancOf_hom (oh_r u o).hom P ..).symm]
    exact Subtype.property (p := fun p : Term × Term => C2 S p.1 p.2) _
  · obtain ⟨_, _, b, b', k⟩ := (evs k _ _ s t).1 _ _ _ _ rfl rfl
    cases a.symm.trans b; cases a'.symm.trans b'; exact k.2
  refine ⟨by simpa using pi.len, fun k => ?_, fun k h => ?_, fun an n n' h a a' => ?_, fun i => ?_, fun h i a b s t => ?_,
    fun k _ _ y _ _ y' s t a a' => ?_, fun k _ _ _ _ _ _ _ _ _ _ _ _ s t => (evs k _ _ s t).2 _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl⟩
  · simp only [inp, List.getD_eq_getElem?_getD]; exact (pi.get .nil k).1
  · have := (pv.get .nil k).2
    have wr : ∀ (l : Term → Term → Bool) (d : Option (Doc Term)), (d.map (·.wire l)).getD .nil = (d.getD .nil).wire l := fun _ d => by cases d <;> rfl
    simp only [← List.map_reverse, List.getElem?_map, wr] at this
    simp only [ent, List.getD_eq_getElem?_getD]; rw [tl (l := p.w.view) (l ▸ h), tl (l := q.w.view) (l' ▸ h)]; exact this
  · obtain ⟨r, -, s, -⟩ := old h a a'
    obtain ⟨y, e1, e2⟩ := lift_st u s
    refine ⟨r, ?_⟩
    unfold anchor; erw [e1, e2]; simp only [mapSt, List.head?_map]
    cases y.ancs.head? with | none => exact .num 0 | some z => exact z.2.2
  · have := (wk.got.get (.n 0) i).1
    erw [List.getElem?_map, List.getElem?_map] at this; exact this
  · obtain ⟨z, e1, e2, -⟩ := wk.hk fun y m z k => by
      obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m; have m := List.getElem?_zip_eq_some.1 m
      exact h j _ _ (by simp only [inp, List.getD_eq_getElem?_getD, List.getElem?_map, m.1, m.2]; exact k)
    rw [e1, List.getElem?_map] at s; rw [e2, List.getElem?_map] at t
    cases g : z[i]? <;> rw [g] at s t <;> cases s; cases t; exact Subtype.property (p := fun p : Term × Term => C2 S p.1 p.2) _
  · obtain ⟨_, _, b, b', k⟩ := (evs k _ _ s t).1 _ _ _ _ rfl rfl
    cases a.symm.trans b; cases a'.symm.trans b'; exact k.1
end LedgerRules.Criterion.UnseenPacks
