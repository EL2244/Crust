import LedgerRules.DevicePayments
import LedgerRules.ConsentApprovesSound
import LedgerRules.BranchRecord
/-! The honest Build is shown as it was asked: the user's test passes. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.DevicePress
open List Safe DefaultFormat
open PS hiding gd
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {V : Vs W} {ys : List (Payee W)} {au vr : W} {D : List (Safe.Call W)}
variable (o P V ys au vr) in
/-- what the pages of an output say -/
def say (h : Hd W) (n : Note W) : Option (W × U × List W) := if V.s.isMine o P au vr h n || Vs.void o P n then none else
  (ys.find? (V.s.fits o n)).bind fun y => if y.own then none else some (V.s.fp o y.a, n.v, y.text)
def Drawn (k : Bool) (v : U) (l : List (Page W)) : Option (W × U × List W) → Prop
  | some y => l = [.to y.1 y.2.1, .text y.2.2] | none => l = [] ∨ l = [.own v k]
theorem drawn {f : Note W → Option (W × U × List W)} {k} (r : List (Pg W)) : ∀ {ns : List (Note W)} {pp : List (List (Page W))}, pp.length = ns.length →
    (∀ x ∈ ns.zip pp, Drawn k x.1.v x.2 (f x.1)) → trips ((pp.map (map .pg)).flatten ++ r) = ns.filterMap f ++ trips r ∧
    (pp.flatten.filterMap fun | .to f v => some (f, v) | _ => none) = (ns.filterMap f).map (fun y => (y.1, y.2.1)) ∧
    ∀ p ∈ pp.flatten, match p with | .acct .. => False | .own _ b => b = k | _ => True
  | [], [], _, _ => ⟨rfl, rfl, nofun⟩
  | n :: ns, l :: pp, e, h => by
    obtain ⟨a, b, c⟩ := drawn r (Nat.succ.inj e) fun x m => h x (.tail _ m)
    have g := h _ (.head _); dsimp only at g
    simp only [map_cons, flatten_cons, filterMap_cons, filterMap_append, append_assoc, forall_mem_append, b]
    cases u : f n <;> rw [u] at g
    · obtain rfl | rfl := g <;> exact ⟨by simp [trips, ← a], rfl, by simp, c⟩
    · cases g; exact ⟨by simp [trips, ← a], rfl, by simp, c⟩
variable (on : ∀ k, P.off k = false) (nc : NC o.H (zero o) D) (yc : ∀ y ∈ ys, (DomainTagNumber.stx, y.text) :: fpC o V.s y.a ⊆ D)
include on nc yc
theorem chk_drawn {q : SReq W} {ls pp k} (h : V.chk o P ys au vr q = some ls)
    (g : ((q.acts false).zip (ls.map fun y => { y with kept := k && y.kept })).mapM (page o P ys) = some pp) :
    pp.length = (q.acts false).length ∧ ∀ x ∈ (q.acts false).zip pp, Drawn k x.1.v x.2 (say o P V ys au vr q.hd x.1) := by
  obtain ⟨m, l, _, _, _, ll, e, rfl⟩ := (Vs.chk_iff on).1 h
  obtain ⟨n, g⟩ := mapM_zip.1 g
  rw [← outsAt_fst (P := P)] at n g ⊢
  refine ⟨by simp [n, ll], fun ⟨x, u⟩ mx => ?_⟩
  obtain ⟨i, a⟩ := getElem?_of_mem mx; obtain ⟨a, b⟩ := getElem?_zip_eq_some.1 a
  rw [getElem?_map] at a; obtain ⟨x, a', rfl⟩ := Option.map_eq_some_iff.1 a
  have li : i < l.length := ll ▸ (List.getElem?_eq_some_iff.1 a').1
  have e := e (x, l[i]) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨a', getElem?_eq_getElem li⟩))
  have g := g ((x.1, { l[i] with kept := k && l[i].kept }), u) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨getElem?_zip_eq_some.2 ⟨by rw [getElem?_map, a']; rfl,
    by rw [getElem?_map, getElem?_append_left li, getElem?_eq_getElem li]; rfl⟩, b⟩))
  generalize l[i] = s at e g
  dsimp only at e g ⊢; unfold say
  split at e
  · subst e; simp only [*, Bool.true_or, ite_true]; exact .inr (by simpa [page, kept] using g.symm)
  split at e
  · subst e; simp only [*, Bool.or_true, ite_true]; exact .inl (by simpa [page, Vs.blank] using g.symm)
  obtain ⟨y, f, rfl⟩ : ∃ y, ys.find? (V.s.fits o x.1) = some y ∧ s = face o V.s y := by
    cases V; exact ((PS.line_iff on).1 e).imp fun _ t => ⟨t.1, t.2.2⟩; exact ((PD.line_iff on).1 e).imp fun _ t => ⟨t.1, t.2.2⟩
  have my := yc y (mem_of_find?_eq_some f)
  simp only [*, Bool.or_self, Bool.false_eq_true, ite_false, Option.bind_some]
  cases w : y.own
  · have nz : V.s.fp o y.a ≠ zero o := nc.ne (my (.tail _ (.head _)))
    simp only [page, face, w, nz, on, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, Bool.false_or] at g
    obtain ⟨y', f', rfl⟩ := Option.map_eq_some_iff.1 g
    have := (nc.args (yc y' (mem_of_find?_eq_some f') (.head _)) (my (.head _)) (beq_iff_eq.1 (find?_some (p := fun z : Payee W => o.H DomainTagNumber.stx z.text == _) f'))).2
    rw [this]; rfl
  · exact .inr (by simpa [page, face, w] using g.symm)
/-- Any whole request (so also one spread before its memo): the test passes if the outputs say what is meant and the numbers are within it -/
theorem consents_of {A d sd R one sole tab B c en ln own l x t f} {q : SReq W} {M : Means W} (tb : tab.find? (·.par.branch == q.hd.branch) = some B) (eP : B.par = P)
    (pi : BranchPress.pick o (row A) q.hd = some (V, true)) (h : pressK o A d sd R one sole tab ys [] c en ln own ⟨q, [], none, l⟩ x = some t) (fe : q.fee = some f) (cd : q.conds = [])
    (pay : (q.acts false).filterMap (say o P V ys (c.avk o d sd) (c.view o sd) q.hd) ~ M.pay) (src : M.src = c.avk o d sd) (ks : M.keys = laneKeys ln own)
    (into : M.into = some M.src ∨ c.own o P ln q = true) (z : M.parts = [] ∧ M.seat = 0 ∧ 0 ≤ M.rest) (ce : q.hd.As.length ≤ M.cells) (cap : (f.2.2.2.toNat : Int) ≤ M.cap)
    (out : M.out = toInt q.hd.vbal) (tip : ∀ s ∈ R.surplus o P q.hd x, s ≤ M.tip) (la : M.lane = q.hd.lane)
    (li : q.hd.till ≠ 0 ∧ q.hd.till.toNat ≤ M.till ∨ ∃ c ∈ q.cells, c.x1.toNat ≤ M.last) : consents M t.2 = true := by
  obtain ⟨t, ps⟩ := t
  obtain ⟨_, a, _, u, pp, v, e⟩ := pressK_iff.1 h
  cases tb.symm.trans a; subst eP
  dsimp only at u v e; subst e
  have f' : q.fee.isSome = true := by rw [fe]; rfl
  obtain ⟨s, ls, ss, p1, p2, p3, p4, p5, p6, rfl⟩ := (pressF_iff on f' cd).1 u
  rw [chk_solo cd, BranchPress.chkB_eq pi] at p3; rw [sign_solo on f' cd] at p5
  rw [if_pos cd, append_nil, pages_solo cd (by simpa using p4)] at v
  obtain ⟨pp, v', rfl⟩ := Option.map_eq_some_iff.1 v
  obtain ⟨n, g⟩ := chk_drawn on nc yc p3.2 v'
  have mi : FReq.mine o B.par ⟨q, [], none, l⟩ c ln = c.own o B.par ln q := by simp [FReq.mine, FReq.whole, p5.2.1]
  have tl : (FReq.tail o B.par ⟨q, [], none, l⟩).1 = f.2.2.1.toNat := by simp [FReq.tail, fe, FReq.sh, FReq.sh?, Sh.x]
  simp only [consents, z.1, Bool.and_eq_true]
  rw [(base_solo rfl cd).2, (base_solo rfl cd).1]
  refine ⟨⟨Bool.and_eq_true_iff.2 ⟨isPerm_iff.2 ?_, ?_⟩, isPerm_iff.2 ?_⟩, all_eq_true.2 fun p m => ?_⟩
  · rw [cons_append, filterMap_cons_none rfl, filterMap_append, filterMap_map, (filterMap_eq_nil_iff (l := Option.toList _)).2 (by intro _ _; rfl), append_nil]
    exact (drawn [] n g).2.1 ▸ pay.map _
  · refine Bool.or_eq_true_iff.2 (into.symm.imp (fun w => all_eq_true.2 fun p m => ?_) fun w => by simp [w, src])
    rcases mem_append.1 m with (_ | ⟨_, m⟩) | m
    · rfl
    · have := (drawn [] n g).2.2 p m; cases p <;> simp_all
    · obtain ⟨_, _, rfl⟩ := mem_map.1 m; simp [mi, w]
  · rw [cons_append, cons_append, append_assoc, trips, (drawn _ n g).1, trips_nil (by simp [tos, Pg.base, FReq.info, cd, filterMap_map, Function.comp_def]), append_nil]
    exact pay; nofun
  · rcases mem_append.1 m with m | m
    · rcases mem_append.1 m with (_ | ⟨_, m⟩) | m
      · simp [src]
      · rw [← map_flatten] at m; obtain ⟨p, m', rfl⟩ := mem_map.1 m
        have := (drawn [] n g).2.2 p m'; cases p <;> simp_all
      · obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl
    · simp only [FReq.info, FReq.fees, fe, cd, tl, tail_solo f', p6, p5.2.1.1, Option.toList_some, Option.toList_none, map_nil, append_nil, map_cons, zip_nil_left, Option.isSome_none,
        Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false, Option.map_some] at m
      rcases m with rfl | rfl | rfl | rfl | rfl
      · simp; omega
      · simp [out, la, tip s p2]
      · refine Bool.or_eq_true_iff.2 (li.imp (fun w => by simpa [w.2, ← UInt64.toNat_inj] using w.1) fun ⟨c, m, w⟩ => ?_)
        obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (isSome_min?_of_mem (mem_map_of_mem (f := fun c => (c.x1.toNat : Int)) m))
        rw [e]; simpa using Int.le_trans ((min?_eq_some_iff.1 e).2 _ (mem_map_of_mem m)) w
      · simp [z, ce]
      · simp [ks]
omit on nc yc in
theorem sumV_le : ∀ l : List (Note W), 0 ≤ sumV l ∧ sumV l ≤ l.length * 2 ^ 64 - l.length
  | [] => by simp [sumV]
  | n :: l => by have := sumV_le l; have := n.v.toNat_lt; simp only [sumV, map_cons, sum_cons, length_cons] at *; omega
omit nc yc in
theorem fit_of {A d sd R one sole tab B c en ln own l x t f} {q : SReq W} (tb : tab.find? (·.par.branch == q.hd.branch) = some B) (eP : B.par = P)
    (h : pressK o A d sd R one sole tab ys [] c en ln own ⟨q, [], none, l⟩ x = some t) (fe : q.fee = some f) (cd : q.conds = []) (n : c.n < 256 ^ 8 ∧ A.cap ≤ 256)
    (k : (q.acts true).length < 2 ^ 64 ∧ q.hd.As.length < 2 ^ 64) (tip : ∀ s ∈ R.surplus o P q.hd x, s.natAbs < 256 ^ 16) : ∀ p ∈ t.2, p.fit = true := by
  obtain ⟨t, ps⟩ := t
  obtain ⟨_, a, b, u, pp, v, e⟩ := pressK_iff.1 h
  cases tb.symm.trans a; subst eP
  dsimp only at u v e; subst e
  have f' : q.fee.isSome = true := by rw [fe]; rfl
  obtain ⟨s, ls, ss, p1, p2, p3, p4, p5, p6, rfl⟩ := (pressF_iff on f' cd).1 u
  rw [sign_solo on f' cd] at p5
  rw [if_pos cd, append_nil, pages_solo cd (by simpa using p4)] at v
  obtain ⟨pp, v', rfl⟩ := Option.map_eq_some_iff.1 v
  have tl : (FReq.tail o B.par ⟨q, [], none, l⟩).1 = f.2.2.1.toNat := by simp [FReq.tail, fe, FReq.sh, FReq.sh?, Sh.x]
  intro p m
  rcases mem_append.1 m with m | m
  · rcases mem_append.1 m with (_ | ⟨_, m⟩) | m
    · exact decide_eq_true n.1
    · rw [← map_flatten] at m; obtain ⟨p, m', rfl⟩ := mem_map.1 m
      obtain ⟨w, a, g⟩ := mem_flatten.1 m'; obtain ⟨n, v⟩ := mapM_zip.1 v'
      obtain ⟨i, li, rfl⟩ := getElem_of_mem a
      have a := v (_, _) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨getElem?_eq_getElem (n ▸ li), getElem?_eq_getElem li⟩))
      cases p <;> try rfl
      dsimp only at a; generalize pp[i] = w at a g; unfold page at a; split at a; cases a; simp at g
      split at a; cases a; simp at g
      obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 a; simp at g
    · obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl
  · simp only [FReq.info, FReq.fees, fe, cd, tl, tail_solo f', p6, p5.2.1.1, p5.2.1.2, Option.toList_some, Option.toList_none, map_nil, append_nil, map_cons, zip_nil_left, Option.isSome_none,
      Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false, Option.map_some] at m
    have := f.2.2.1.toNat_lt; have := f.2.2.2.toNat_lt; have := q.hd.vbal.toNat_lt; have := q.hd.till.toNat_lt; have := q.hd.branch.toNat_lt; have := tip s p2; have := sumV_le (q.acts true)
    rcases m with rfl | rfl | rfl | rfl | rfl <;> simp only [Pg.fit, all_cons, all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, all_eq_true]
    · omega
    · unfold toInt; split <;> omega
    · refine ⟨by omega, fun y e => ?_⟩
      obtain ⟨c, _, rfl⟩ := mem_map.1 (min?_mem (Option.mem_toList.1 e)); have := c.x1.toNat_lt; omega
    · omega
    · have b := (Bool.and_eq_true_iff.1 b).2; rw [on, Bool.false_or] at b
      cases ln <;> cases own <;> simp [laneKeys] at b ⊢ <;> omega
variable (o P V ys au vr) in
omit on nc yc in
/-- the calls kept apart: seeds and rcm of each payee and of the record's change (value v), on each output of q -/
def meanC (v : U) (q : SReq W) : List (Safe.Call W) := ys.flatMap (fun y => (DomainTagNumber.stx, y.text) :: fpC o V.s y.a) ++ (q.acts false).flatMap fun n =>
  ys.flatMap (fun y => [(DomainTagNumber.rcm, [seed o y.r (V.s.fp o y.a) n.v y.text (PS.hr o y.a.ek y.a.pk), n.psi]), (DomainTagNumber.ss, [y.r, V.s.fp o y.a, (val o).n n.v, o.H DomainTagNumber.stx y.text, PS.hr o y.a.ek y.a.pk])]) ++
  (V.s.mine o P au vr q.hd).toList.flatMap fun m => [(DomainTagNumber.rcm, [V.s.seedC o vr m.1 v, n.psi]), (DomainTagNumber.sk, [V.s.key o vr 2 0, V.s.par o, o.num (6 : Nat), o.num (m.1 + 2 ^ 128 * v.toNat : Nat)])]
omit yc in
/-- the outputs of the recursive design's Build (build_outs), under a record of the ask's change, say the public payees -/
theorem say_perm (num : NumInj o) {x r ck j c} {ps : Nat → W} {q0 : Req (Note W) W} {q : SReq W} (a : V.req o P au vr x r = some (ck, j, ys, q0)) (k : meanC o P V ys au vr r.chg q ⊆ D)
    (pm : q.acts false ~ q0.outs.zipIdx.map fun y => ⟨y.1.1, ps y.2, o.H DomainTagNumber.rcm [y.1.2.2, ps y.2], .ofNat y.1.2.1⟩)
    (mi : V.s.mine o P au vr q.hd = some (j, c, fun s => ⟨(pakV o au vr j).pk o P, s, o.H DomainTagNumber.rcm [V.s.seedC o vr j r.chg, s], r.chg⟩))
    (ad : ∀ y ∈ r.to, y.1.j < 2 ^ 128 ∧ (V.s.inner y.1.j = false → y.1.pk ≠ zero o ∨ y.2.1 ≠ 0)) :
    (q.acts false).filterMap (say o P V ys au vr q.hd) ~ (r.to.filter (!V.s.inner ·.1.j)).map fun y => (V.s.fp o y.1, y.2) := by
  have tt := let ⟨_, _, _, _, _, _, t⟩ := (Vs.req_inv a).2.2.2.2.2.2; t
  obtain ⟨⟨_, _, _, q1⟩, a1, h⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨d, -, h1⟩ := Option.bind_eq_some_iff.1 a1
  obtain ⟨l, vs, ey, el, eo⟩ : ∃ (l : List (Payee W × U)) (vs : List W), ys = l.map (·.1) ∧ r.to = l.map (fun y => (y.1.a, y.2, y.1.text)) ∧
      q0.outs = ((pakV o au vr j).pk o P, r.chg.toNat, V.s.seedC o vr j r.chg) :: (l.map (fun y => (y.1.a.pk, y.2.toNat, seed o y.1.r (V.s.fp o y.1.a) y.2 y.1.text (PS.hr o y.1.a.ek y.1.a.pk))) ++ vs.map fun s => (zero o, 0, s)) := by
    cases h1; cases h
    exact ⟨_, (range _).map fun a : Nat => o.H DomainTagNumber.sco [d.ck, o.num a, zero o, zero o], rfl, by rw [map_map]; exact (zipIdx_map_fst ..).symm, by simp [Function.comp_def]; rfl⟩
  clear h h1 a1
  rw [eo, zipIdx_cons, map_cons, zipIdx_append, map_append, zipIdx_map, map_map, zipIdx_map, map_map] at pm
  refine (pm.filterMap _).trans (.of_eq ?_)
  rw [filterMap_cons_none (by simp [say, isMine, mi]), filterMap_append, (filterMap_eq_nil_iff (l := map _ (vs.zipIdx _))).2 (forall_mem_map.2 fun _ _ => by simp [say, Vs.void]), append_nil,
    filterMap_map, el, filter_map, map_map, ← zipIdx_map_fst (0 + 1) l, filter_map, map_map, zipIdx_map_fst, ← filterMap_eq_filter, map_filterMap]
  refine filterMap_congr fun y m => ?_
  have ml := fst_mem_of_mem_zipIdx m
  have my : y.1.1 ∈ ys := ey ▸ mem_map_of_mem ml
  have mn := pm.symm.subset (.tail _ (mem_append_left _ (mem_map_of_mem m)))
  simp only [Function.comp_def, Prod.map, id, UInt64.ofNat_toNat] at mn ⊢
  have kn := fun c u => k (mem_append_right _ (mem_flatMap.2 ⟨_, mn, u⟩) : c ∈ _)
  have ky := fun z mz c u => kn c (mem_append_left _ (mem_flatMap.2 ⟨z, mz, u⟩))
  have kf := fun z mz c u => k (mem_append_left _ (mem_flatMap.2 ⟨z, mz, u⟩) : c ∈ _)
  have km := fun c u => kn c (mem_append_right _ (mem_flatMap.2 ⟨_, Option.mem_toList.2 mi, u⟩))
  have jl (z) (mz : z ∈ ys) : z.a.j < 2 ^ 128 := let ⟨_, t⟩ := (tt z mz).1; (ad _ t).1
  obtain ⟨z, fz⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨y.1.1, my, beq_self_eq_true _⟩ :
    (ys.find? (V.s.fits o ⟨y.1.1.a.pk, ps y.2, o.H DomainTagNumber.rcm [seed o y.1.1.r (V.s.fp o y.1.1.a) y.1.2 y.1.1.text (PS.hr o y.1.1.a.ek y.1.1.a.pk), ps y.2], y.1.2⟩)).isSome)
  have mz := mem_of_find?_eq_some fz
  have e1 := (cons.inj (nc.args (ky _ my _ (.head _)) (ky _ mz _ (.head _)) (congrArg Note.rcm (beq_iff_eq.1 (find?_some (p := V.s.fits o _) fz)))).2).1
  have e2 := (nc.args (ky _ my _ (.tail _ (.head _))) (ky _ mz _ (.tail _ (.head _))) e1).2
  simp only [cons.injEq, and_true, true_and] at e2
  have ea := (PS.fp_binds nc num (fun c u => kf _ my c (.tail _ u)) (fun c u => kf _ mz c (.tail _ u)) (jl _ my) (jl _ mz) e2.2.1).2
  have et := (nc.args (kf _ my _ (.head _)) (kf _ mz _ (.head _)) e2.2.2.1).2
  simp only [say, fz, Option.bind_some, (tt z mz).2, ← ea, ← et, Option.guard]
  obtain w | w := (Bool.eq_false_or_eq_true (V.s.inner y.1.1.a.j)).symm
  · rw [if_neg]; · simp [w]
    simp only [isMine, mi, Option.any_some, Vs.void, on, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or]
    refine ⟨fun e => ?_, fun e => ((ad _ (el ▸ mem_map_of_mem ml)).2 w).elim (· e.2) (· e.1)⟩
    exact absurd (nc.args (km _ (.tail _ (.head _))) (ky _ my _ (.tail _ (.head _))) (cons.inj (nc.args (km _ (.head _)) (ky _ my _ (.head _)) (congrArg Note.rcm e)).2).1).1 (by decide)
  · simp [w]
omit on yc in
/-- Build is shown as asked (w: the cc words, any). into: a bundle with a lane coin or no input shows O pages unless the card's own lane key signs. -/
theorem build_consents (hP : P.Ok) (ow : P.own = false) (num : NumInj o) (L : PS.Law o V.s) {A d sd R one sole tab B en ln own l y t Au low live x r os p0 w} {c : Card W} {M : Means W}
    (b : DefaultFormat.build o P Au V low live (c.avk o d sd) (c.view o sd) x r os = some (p0, ys)) (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o (c.avk o d sd) (c.view o sd) y.1.2).pk o P)
    (nz : ∀ y ∈ r.to, y.1.pk ≠ zero o ∨ y.2.1 ≠ 0) (tb : tab.find? (·.par.branch == P.branch) = some B) (eP : B.par = P) (my : (V, true) ∈ row A P.branch)
    (u : ∀ Z ∈ row A P.branch, Z.1.s.par o = V.s.par o → Z = (V, true)) : let q := (p0.withMemo (p0.q.hd.memo ++ w)).q
    meanC o P V ys (c.avk o d sd) (c.view o sd) r.chg q ⊆ D → pressK o A d sd R one sole tab ys [] c en ln own ⟨q, [], none, l⟩ y = some t →
    (M.src = c.avk o d sd → M.pay ~ r.to.map (fun y => (V.s.fp o y.1, y.2)) → M.keys = laneKeys ln own →
      M.into = some M.src ∨ r.ins ≠ [] ∧ r.ext.coin = 0 ∨ c.own o P ln q = true → M.parts = [] ∧ M.seat = 0 ∧ 0 ≤ M.rest → q.hd.As.length ≤ M.cells → (r.cap.toNat : Int) ≤ M.cap →
      M.out = r.pub → (∀ s ∈ R.surplus o P q.hd y, s ≤ M.tip) → M.lane = r.lane → r.ext.till ≠ 0 ∧ r.ext.till ≤ M.till ∨ (bX1 P x r.ext.till).toNat ≤ M.last → consents M t.2 = true) ∧
    (c.n < 256 ^ 8 ∧ A.cap ≤ 256 → (∀ s ∈ R.surplus o P q.hd y, s.natAbs < 256 ^ 16) → ∀ p ∈ t.2, p.fit = true) := by
  intro q k h
  obtain ⟨r', ak, b⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨hs, kk, _, er⟩ := ask_spec hP.on ak
  have hi' : ∀ y ∈ r'.ins, y.2.pk = (pakV o (c.avk o d sd) (c.view o sd) y.1.2).pk o P := by rw [er]; exact hi
  obtain ⟨ck, j, q0, all, f, a, Bt, sz, _, ch⟩ := Vs.build_built (rg := False) hP b hi' nofun
  obtain ⟨e1, e2, e3, e4, ec, ⟨_, ej⟩, _⟩ := Vs.req_inv a
  have br : q.hd.branch = P.branch := Bt.ok.branch
  have fe : q.fee = some f := Bt.ok.fee hP
  have cp := (Bt.ok.cells_pos hP).1; have la := Bt.ok.lenAs
  refine ⟨fun src pay ks into z ce cap out tip ln' li => ?_, fun n => fit_of hP.on (br ▸ tb) eP h fe Bt.ok.conds n ⟨?_, ?_⟩⟩
  · have bl := Vs.build_lane b
    obtain ⟨_, a', b⟩ := Option.bind_eq_some_iff.1 b
    cases a.symm.trans a'
    obtain ⟨p, b1, b⟩ := Option.bind_eq_some_iff.1 b
    obtain ⟨m, b2, b⟩ := Option.bind_eq_some_iff.1 b
    obtain ⟨_, -, b⟩ := Option.bind_eq_some_iff.1 b
    cases b
    obtain ⟨-, ps, pm⟩ := build_outs (nk := fun j => (pakV o (c.avk o d sd) (c.view o sd) j).nk) hP ow b1 fun y m => ⟨hi' y (e1 ▸ m), rfl, rfl⟩
    obtain ⟨cn, c1, b2⟩ := Option.bind_eq_some_iff.1 b2
    cases (Bt.ok.chg hP).symm.trans c1
    obtain ⟨es, pa⟩ : ∃ es, V.s.parse o q.hd.memo = some (V.s.ownRec o (c.view o sd) ((p.withMemo m).change o f).psi f.2.1 f.2.2.1 j r'.chg, es) := by
      show ∃ es, V.s.parse o (m ++ w) = _
      rw [← Option.some.inj b2]; exact ⟨_, by simp [parse, ownRec, mask, Plan.change, Plan.withMemo]; rfl⟩
    have mi := mine_rec (P := P) (au := c.avk o d sd) (h := q.hd) L (show (p.withMemo m).q.hd.As.getLast? = _ by
      rw [getLast?_eq_getElem?, Plan.change, getD_eq_getElem?_getD, ← la, getElem?_eq_getElem (by omega)]; rfl) (ej ▸ L.inn.1) pa
    have so (z) : V.s.inner (DefaultFormat.self o P V (c.avk o d sd) (c.view o sd) z).j = true ∧ (DefaultFormat.self o P V (c.avk o d sd) (c.view o sd) z).j < 2 ^ 128 := by
      have : ∀ x, V.s.inner (V.s.inn x) = true := fun x => by have := L.ver; simp only [inner, inn, idx, beq_iff_eq]; omega
      cases V <;> exact ⟨this _, L.inn.1⟩
    have sp := say_perm hP.on nc num (q := q) a (by rw [er]; exact k) pm mi fun y m => by
      rw [er] at m; rcases mem_append.1 m with m | m
      · exact ⟨L.lt (hs y m), fun _ => nz y m⟩
      · obtain ⟨_, _, rfl⟩ := mem_map.1 m; exact ⟨(so _).2, fun e => by rw [(so _).1] at e; cases e⟩
    have hd := Bt.hd; have au := Bt.au; have fv := Bt.fee.2.1; have wn := Bt.ok.win
    dsimp only at hd au fv wn; rw [e2, e4, er] at hd; rw [e1, er] at au; rw [e3, er] at fv; rw [e4, er] at wn; rw [er] at bl; dsimp only at hd au fv wn bl
    refine consents_of hP.on nc (fun y m _ u => k (mem_append_left _ (mem_flatMap.2 ⟨y, m, u⟩))) (br ▸ tb) eP (BranchPress.pick_of (br ▸ my) (br ▸ u) (by rw [pa]; rfl)) h fe Bt.ok.conds
      (sp.trans (.trans (.of_eq ?_) pay.symm)) src ks (into.imp_right (·.elim (fun g => ?_) id)) z ce (fv ▸ cap) (out.trans hd.1.symm) tip (ln'.trans bl.symm)
      (li.imp (fun g => ⟨fun e => g.1 (hd.2.2.2.symm.trans (congrArg UInt64.toNat e)), hd.2.2.2 ▸ g.2⟩) fun g => ⟨_, getElem_mem cp, wn _ (getElem_mem cp) ▸ g⟩)
    · rw [er]; dsimp only
      rw [filter_append, filter_eq_self.2 fun y m => by rw [has_out (hs y m)]; rfl, (filter_eq_nil_iff (l := map _ _)).2 (forall_mem_map.2 fun _ _ => by simp [(so _).1]), append_nil]
    · have a1 : q.hd.coin = 0 := hd.2.2.1.trans g.2
      have a2 : q.tau = none := (au.resolve_right fun e => g.1 e.1).2.1
      simp [Card.own, a1, a2]
  · have := p0.q.hd.n.toNat_lt; have := Bt.ok.n.1
    have : (p0.q.acts true).length ≤ all.length := by rw [SReq.acts, Bt.ok.flat hP, length_map]; exact Nat.le_trans (length_filter_le ..) (Nat.le_of_eq (length_map _))
    exact Nat.lt_of_le_of_lt this (by omega)
  · have := p0.q.hd.n.toNat_lt; have := Bt.ok.n; have := hP.C.1
    have : P.cells all.length ≤ all.length := by
      unfold Par.cells; refine Nat.div_le_of_le_mul ?_
      obtain ⟨c, e⟩ : ∃ c, P.C = c + 1 := ⟨P.C - 1, by omega⟩
      have := Nat.le_mul_of_pos_right c (show 0 < all.length by omega); rw [e, Nat.succ_mul]; omega
    show p0.q.hd.As.length < _; rw [la, Bt.ok.len]; omega
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.consents_of
#print axioms LedgerRules.ChainCircuits.DevicePress.build_consents
