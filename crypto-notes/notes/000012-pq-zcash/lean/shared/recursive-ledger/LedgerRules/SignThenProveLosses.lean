import LedgerRules.SignedStepsLoseOrder
import LedgerRules.ProfileBoxLaws
import LedgerRules.ServiceLostSyncList
/-! LOST at the standard dials: order and delegAll for the sign-then-prove node (both views); order for W where the host strips. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c}
/-- without signatures, the premises of every step rest on no honest key -/
theorem via_free : ∀ {st : Steps c} {tab tb}, runSteps E w none [] tab st = some tb → (∀ y ∈ tab, ∃ s, c.R y.1 y.2 = some s ∧ s.all (sigOk E w []) = true) →
    ∀ op ps, .via op ps ∈ st → ∀ f ∈ ps, ∃ x s, c.R f x = some s ∧ s.all (sigOk E w []) = true
  | .own _ _ :: _, _, _, h, t, op, ps, m => by
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨s, e, h⟩ := bind_some h; obtain ⟨_, g, h⟩ := bind_some h
    exact via_free h (forall_mem_cons.2 ⟨⟨s, e, guard_some.1 g⟩, t⟩) op ps ((mem_cons.1 m).resolve_left nofun)
  | .via _ _ :: _, _, _, h, t, op, ps, m => by
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨pr, a, h⟩ := bind_some h; obtain ⟨⟨_, _⟩, _, h⟩ := bind_some h
    obtain ⟨s, e, h⟩ := bind_some h; obtain ⟨_, g, h⟩ := bind_some h
    have u := restrict_sub a
    rcases mem_cons.1 m with q | m
    · cases q; intro f mf
      obtain ⟨y, my, rfl⟩ := mem_map.1 ((restrict_fst a).symm ▸ mf : f ∈ pr.map (·.1))
      exact ⟨_, t y (u y my)⟩
    · refine via_free h (forall_mem_cons.2 ⟨⟨s, e, all_eq_true.2 fun z mz => ?_⟩, t⟩) op ps m
      obtain ⟨y, my, q⟩ := mem_flatMap.1 (contains_iff_mem.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 (guard_some.1 g)).2 z mz))
      obtain ⟨_, r, k⟩ := t y (u y my)
      rw [r] at q; exact all_eq_true.1 k z q
end LedgerRules
namespace LedgerRules.ChainCircuits.Late
open Safe List SortingForm
open Boxed (ord)
variable {P : Par} {Hs : Hist} {em full ride : Bool} {cap : Option Nat} {mde : Mode}
def ready (Y : X.Kind P Hs) (mde : Mode) : Bool := (run (Boxed.env Term.lt) (World.start (X.coreX (Y Term symOps))) Boxed.depositMoves).any fun w =>
  primed (Boxed.env Term.lt) mde (fun p : Plan Term => p.q.hd.coin) w && (noteAt w (.out 0 0)).all ((X.coreX (Y Term symOps)).value · ≤ 9)
/-- a core like the design (Variants.Lv) loses order if the steps that late keeps fail for a built plan under an honest key -/
theorem lost_X [Flo P Hs] {Y : X.Kind P Hs} (L : Variants.Lv (Y Term symOps)) (hP : P.Ok) (pv : P.Live) (law : Law symOps P Hs) (du : ∀ ok, Decl law ok)
    (need : ∀ E (w : World (X.coreX (Y Term symOps))) (p : Plan Term) (ks : Acct → PK Term) all f x1 rg ch ss co z q tb, PlanOk symOps P p (fun j => (ks (0, j)).nk) all f x1 rg →
      (X.coreX (Y Term symOps)).prove ks () ch p ss [] 0 0 co = some z → runSteps E w none [] [] (z.2.1.filter (unbare E q)) = some tb → honestKey E w p.au = false)
    (h : ready Y mde = true) : ¬ Meets Y.design mde .order := fun k => by
  have ev : EnvOk _ (Boxed.env Term.lt) := envOk_sym ord
  let N : Slot _ P Hs := .plain law.toSound (by rw [pv.vt]; rfl)
  have lv := fun mde g (hg : g ∈ lively) ms w (r : run (Boxed.env Term.lt) (World.start _) ms = some w) => Variants.live_X (mde := mde) (N := N) L law (du _) pv.n pv.win ev
    ⟨nc_sym _ _, ev.num, hP⟩ r hg (fun _ => Variants.tmp_sym _ hP (run_inv r)) (Subset.refl _)
  obtain ⟨ms, w, r, z⟩ := order_lost (cn := fun p : Plan Term => p.q.hd.coin) rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ ch _ _ _ _ _ z e => by
      obtain ⟨_, e, _⟩ := L.inv e
      obtain ⟨_, _, _, _, q, _⟩ := prove_mem e
      exact ⟨_, congrArg (fun b : Blk Term => b.flatten.map Prod.fst) ((L.mk1 ch ch z.1).1.trans (congrArg ([·]) q)), rfl⟩)
    (forall_mem_cons.2 ⟨lv _ _ (by decide), forall_mem_cons.2 ⟨fun _ _ r => X.no_win (N := N) L.like ⟨nc_sym _ _, ev.num, hP⟩ (Subset.refl _) (run_inv r) ev _ _ (by decide),
      forall_mem_singleton.2 (lv _ _ (by decide))⟩⟩)
    (fun _ _ _ _ _ r f hn hy => Variants.swept (N := N) L law (du _) ev pv.n pv.win ⟨nc_sym _ _, ev.num, hP⟩ (run_inv r) f (subset_append_left _ _) hn hy (subset_append_right _ _))
    (fun w _ _ x _ _ _ i hx ne nb ⟨a, ma, ea⟩ e => Option.eq_none_iff_forall_ne_some.2 fun tb ru => by
      obtain ⟨_, _, _, _, _, _, _, _, B⟩ := Variants.plan_built L hP i hx
      refine Bool.eq_false_iff.1 (need _ w _ _ _ _ _ _ _ _ _ _ _ _ B.ok e ru) (any_eq_true.2 ⟨a, ma, ?_⟩)
      rw [(B.au.resolve_right fun g => ne g.1).2.2, ← ea]
      exact Bool.and_eq_true_iff.2 ⟨by simpa [ea] using nb, beq_iff_eq.2 rfl⟩) h
  exact nomatch z.symm.trans ((solo_iff fun _ => rfl).2 k _ _ _ ms w ord r)
theorem has_S (hP : P.Ok) {p : Plan Term} {nk all f x1 rg} (h : PlanOk symOps P p nk all f x1 rg) {a : Arch Term (Hs.S Term)} {fee n y}
    (e : prove symOps P Hs a nk p [] fee n = some y) : ∃ x v, .own (.s x) (.s v) ∈ y.2 ∧ ∀ s, R symOps P Hs box (.s x) (.s v) = some s → ∃ m, s = [(p.au, m)] := by
  obtain ⟨an, ws, _, hw, _, _, q⟩ := prove_inv symOps P Hs (k := y.1) (st := y.2) e
  have l : 0 < ws.length := by have := (h.wits_inv hw).1; have := (h.cells_pos hP).1; omega
  refine ⟨_, _, q ▸ mem_map_of_mem ((mem_tabOf symOps P).2 ⟨0, _, getElem?_eq_getElem l, .inr rfl⟩), fun s r => ?_⟩
  obtain ⟨_, _, u⟩ := LedgerRules.mapM_mem hw _ (getElem_mem l)
  obtain ⟨_, _, u⟩ := bind_some u; obtain ⟨_, _, u⟩ := bind_some u
  have := (Option.ite_none_right_eq_some.1 r).2
  rw [hP.on, ← Option.some.inj u] at this
  exact ⟨_, (Option.some.inj this).symm⟩
theorem freeSig {c : Core Term} {E} {w : World c} {k m} (h : [(k, m)].all (sigOk E w []) = true) : honestKey E w k = false := by simpa [sigOk] using h
theorem lost_views [Flo P Hs] (hP : P.Ok) (pv : P.Live) (law : Law symOps P Hs) (du : ∀ ok, Decl law ok)
    (h : (ready (Nd.kind P Hs em cap) mde && ready (Vw.kind P Hs em) mde) = true) :
    ¬ Meets (node P Hs em cap) mde .order ∧ ¬ Meets (nodeC P Hs em) mde .order := have h := Bool.and_eq_true_iff.1 h
  ⟨lost_X (Y := Nd.kind P Hs em cap) (Variants.lvV.prof cap) hP pv law du (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b e ru => by
      obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨_, _, m, u⟩ := has_S hP b e'
      obtain ⟨s, r, k⟩ := runs_own ru _ _ (mem_filter.2 ⟨m, rfl⟩)
      obtain ⟨_, rfl⟩ := u s r; exact freeSig k) h.1,
   lost_X (Y := Vw.kind P Hs em) Variants.lvV hP pv law du (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b e ru => by
      obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨_, _, m, u⟩ := has_S hP b e'
      obtain ⟨s, r, k⟩ := runs_own ru _ _ (mem_filter.2 ⟨m, rfl⟩)
      obtain ⟨_, rfl⟩ := u s r; exact freeSig k) h.2⟩
/-- W: the strip reads the signed row -/
theorem lost_W {two R} [Flo P (hGap P two R)] (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (h : ready (X.kindW P two R full ride) mde = true) :
    ¬ Meets (X.kindW P two R full ride).design mde .order :=
  lost_X (Variants.lvW full ride) hP pv (hGap_law _ _ hP _ (ord_of ord) (numInj_sym _) hl) (fun _ => (decl_hGap hP hl).any _) (fun _ _ p _ _ _ _ _ _ _ _ _ _ _ b e ru => by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨a, l, q⟩ := exists_cons_of_length_pos (b.cells_pos hP).1
    have m : _ ∈ p.links symOps P := mem_map_of_mem (a := ((a, a), 0)) (by simp [q])
    obtain ⟨x, s, r, k⟩ := via_free ru nofun _ _ (mem_filter.2 ⟨mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, .tail _ (.tail _ (.head _))⟩), rfl⟩) _ (.tail _ (.head _))
    cases x <;> try cases r
    obtain ⟨u, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 r
    have u := beq_iff_eq.1 u
    injection u with _ u; injection u with u
    exact (show p.au = _ from u) ▸ freeSig k) h
/-! delegAll: the authority relation S needs the blinds, which the job withholds -/
section
open Key
variable {W : Type} [DecidableEq W] {o : Ops W} {Hs : Hist} {Q : W → Prop}
/-- the words of a plan that a job is made of -/
def dJ (p : Plan W) : Doc W := .list [dHd p.q.hd, dl (fun c => .cons (dl dAct c.acts) (.ws [c.z, c.rho])) p.q.cells,
  .ws [p.dr.tr, p.dr.gr], dl (dl dHX) p.hx, dLink p.prev]
theorem prove_s {X} {ar : Arch W X} {nk p sig fee n z c cs y ys} (e : prove o P Hs ar nk p sig fee n = some z)
    (a : p.q.cells = c :: cs) (b : p.hx = y :: ys) : ∃ x v, .own (.s x) (.s v) ∈ z.2 ∧ v.blinds = c.blinds := by
  obtain ⟨an, -, e⟩ := Option.bind_eq_some_iff.1 e
  replace e := bind_some e; obtain ⟨ws, hw, e⟩ := e
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  cases e
  simp only [Plan.wits, a, b, List.map_cons, List.zip_cons_cons, List.zipIdx_cons] at hw
  obtain ⟨v, r, s, _, rfl⟩ := mapM_cons_some hw
  replace s := bind_some s; obtain ⟨_, -, s⟩ := s
  replace s := bind_some s; obtain ⟨_, -, s⟩ := s
  cases s
  exact ⟨_, _, .tail _ (.head _), rfl⟩
variable (h : Open o P Hs Q)
include h
theorem pos {au e nk hx find ps} {c : Cell W} (a : ∀ x ∈ c.acts, (dAct x).Cl Q) (hk : ∀ j, Q (nk j)) (b : ∀ y ∈ hx, Q y.1)
    (s : c.pos o P au e nk hx find = some ps) : ∀ p ∈ ps, QPos Q p := by
  intro p hp
  obtain ⟨⟨bl, i⟩, _, s⟩ := LedgerRules.mapM_mem s p hp
  have fin : ∀ {p0 : Pos W U Bool} {b : Bool} {f : Option (Path W Bool)},
      (if b then f.map ({ p0 with path := · }) else some p0) = some p → QPos Q p0 → QPos Q p := fun s t => by
    split at s
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 s; exact t
    · cases s; exact t
  refine fin s ?_
  split
  · rename_i x y ex ey
    obtain ⟨n, t, r⟩ := cl_act.1 (a x (List.mem_of_getElem? ex))
    obtain ⟨_, n2, n3⟩ := cl_note.1 n
    refine ⟨⟨h.hash, q_ite (hk _) (b y (List.mem_of_getElem? ey)), t, q_ite n2 h.hash, q_ite n3 h.z⟩, ?_⟩
    cases v : x.vr with
    | none => exact h.noRow
    | some w => exact r w v
  · exact ⟨⟨h.hash, h.z, h.z, h.z, h.z⟩, h.noRow⟩

theorem job {low ar ks ch p ss f d} (hv : P.vt.on = false) (a : (dJ p).Cl Q) (hk : ∀ j, Q (ks (0, j)).nk) :
    ((coreAt o P Hs low ar).job ks ch p ss f d).1.Cl Q := by
  unfold dJ dHX at a; cl_simp at a
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  refine cl_dl.2 fun s hs => ?_
  generalize e : ChainCircuits.prove o P Hs _ _ p _ _ _ = y at hs
  cases y with
  | none => cases hs
  | some y =>
    obtain ⟨an, _, _, ws, hw, _, _, e2⟩ := Key.prove_inv e
    obtain ⟨w, mw, k, rfl | rfl⟩ := e2 s hs
    · refine h.job (h.vpub (h.body a1 fun on => nomatch hv.symm.trans on) h.hash k) ?_
      obtain ⟨⟨⟨c, hx, lk, pv⟩, i⟩, m, e⟩ := LedgerRules.mapM_mem hw w mw
      obtain ⟨mc, m⟩ := List.of_mem_zip (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 m))
      obtain ⟨mx, m⟩ := List.of_mem_zip m
      replace e := bind_some e; obtain ⟨ps, s, e⟩ := e
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      cases e
      refine ⟨⟨h.al _ _ (a2 c mc).2.1, (a2 c mc).2.2, q_ite a3.1 h.z, q_ite a3.2 h.z, h.hash⟩, pos h (a2 c mc).1 hk (a4 hx mx) s, ?_⟩
      rcases List.mem_cons.1 (List.of_mem_zip m).2 with rfl | m
      · exact a5
      · obtain ⟨c', mc', rfl⟩ := List.mem_map.1 m; exact cl_link.2 ⟨h.hash, h.hash, (a2 c' mc').2.2⟩
    · exact cl_nil
end

/-- the coins of the first step, coin keys on them, and the blind of the first empty position -/
def sec : Term → Bool
  | .coin 3 _ => true
  | .h 8 (.cons _ (.cons (.coin 3 _) _)) => true
  | .h 32 (.cons (.h 8 (.cons _ (.cons (.coin 3 _) _))) (.cons _ (.cons (.num 6) .nil))) => true
  | _ => false
theorem sec_known {K x} (h : ∀ k ∈ K, sec k = false) (e : Term.known K x = true) : sec x = false := by
  have n : ∀ x, sec x = true → K.contains x = false := fun x s =>
    Bool.eq_false_iff.2 fun m => nomatch s.symm.trans (h x (List.contains_iff_mem.1 m))
  unfold sec
  split <;> first | rfl | simp only [Term.known, Term.built, n (.coin 3 _) rfl, n (.h 8 (.cons _ (.cons (.coin 3 _) _))) rfl,
    n (.h 32 (.cons (.h 8 (.cons _ (.cons (.coin 3 _) _))) (.cons _ (.cons (.num 6) .nil)))) rfl, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.false_eq_true] at e
theorem sec_tag {t a} (h : t ≠ 8 ∧ t ≠ 32) : sec (.h t a) = false := by
  unfold sec; split <;> first | rfl | (rename_i e; cases e; try omega)

def env : Env Term := symEnv [(0, 0), (1, 0)] [] Term.lt
/-- party 0 deposits 5 to party 1 -/
def depositMoves (c : Core Term) : List (Move c) := [.plan 0 0 0
  { ins := [], outs := [(.acct (1, 0), 5, 0)], pub := -7, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0, .join 0 [] [], .press 0 []]
/-- all that is read off the run; no proof is computed -/
def readyD {c : Core Term} (pl : c.Plan → Plan Term) (mde : Mode) (w : World c) : Bool := let n : Node _ := ⟨[0], [], c.init, [], true⟩
  fair mde w && w.t != 1 && (w.plan? 0).any fun x => x.alone && x.txid.isSome && !(approval x).isEmpty && LedgerRules.due env w x n &&
    x.req.ins.isEmpty && x.req.ext.coin != 0 &&
    (dJ (pl x.plan)).words.all (!sec ·) && !(pl x.plan).hx.isEmpty && (pl x.plan).q.cells.head?.any (·.blinds.any sec)

/-- where game reprove is met and the shield is planned with an empty position, delegAll is lost -/
theorem deleg_of {mde} (hv : P.vt.on = false) (nf : ∀ a b, sec (Hs.Nf (val symOps) a b) = false) (rp : LedgerRules.Solo (node P Hs em cap) mde .reprove)
    (t : (run env (World.start _) (depositMoves (node P Hs em cap Term symOps))).any (readyD (fun p => p) mde) = true) :
    ¬ LedgerRules.Solo (node P Hs em cap) mde .delegAll := fun h => by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  simp only [readyD, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, bne_iff_ne] at t
  obtain ⟨⟨f, t0⟩, x, hx, ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, c, hc, z, mz, sz⟩ := t
  have hn : w.nodes[0]? = some _ := pre_get (run_ok inv_start r).1.le.nodes rfl
  have won : ∀ g, winAt env w 0 _ g = true → win mde env w g = true := fun g a => Bool.and_eq_true_iff.2
    ⟨by rw [f, (fair_fair0 f).1]; simp, List.any_eq_true.2 ⟨(_, 0), List.mem_zipIdx_iff_getElem?.2 hn, a⟩⟩
  cases e : (step env w (.prove 0 0 0 x.req.cap 0 [])).bind fun w' => tryMine env w' 0 [w.packs.length] with
  | none =>
    refine Bool.eq_false_iff.1 (rp _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx, ?_⟩))
    have d : 0 ∈ diskIds w x.p := by simp [diskIds]
    simp only [t1, t2, t3, t4, t5, hn, bne_iff_ne.2 t6, List.zipIdx_cons, List.zipIdx_nil, List.any_cons, List.any_nil, List.all_nil,
      List.map_nil, Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and,
      Bool.or_false]
    exact List.any_eq_true.2 ⟨0, d, by rw [e]; rfl⟩
  | some b =>
    obtain ⟨x', k, _, _, _, a, _, ⟨st, _, _, pr, _⟩, _⟩ := (prove_mine hn rfl hn).1 e
    cases hx.symm.trans a
    obtain ⟨_, p1, q⟩ := Option.map_eq_some_iff.1 pr
    obtain ⟨y, pr', rfl⟩ := Option.map_eq_some_iff.1 p1
    cases q
    obtain ⟨cs, hc⟩ := List.head?_eq_some_iff.1 hc
    obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (List.isEmpty_eq_false_iff.1 t8)
    obtain ⟨s, v, m, bl⟩ := prove_s pr' hc hu
    refine Bool.eq_false_iff.1 (h _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx,
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨t1, t2⟩, Bool.or_eq_true_iff.2 (.inr ((Option.any_eq_true _ _).2
        ⟨_, pr, List.any_eq_true.2 ⟨_, m, (Bool.not_eq_true' _).mpr (Bool.and_eq_false_iff.2 (.inl (Bool.eq_false_iff.2 fun g => ?_)))⟩⟩))⟩⟩))
    have op : Key.Open symOps P Hs (sec · = false) := ⟨fun _ _ t => sec_tag ⟨t.2.1, t.2.2.1⟩,
      fun _ _ => by unfold sec; split <;> first | rfl | (rename_i e; cases e), fun _ _ _ => rfl, fun _ => rfl, nf,
      fun on => nomatch hv.symm.trans on⟩
    refine Bool.eq_false_iff.1 (sec_known (all_app (all_app (job (low := fun _ => 0) (ss := []) op hv t7 fun _ => rfl) fun _ m => absurd m List.not_mem_nil)
      (List.forall_mem_map.2 fun i _ => ?_)) (can_iff.1 g z ?_)) sz
    · show sec (.coin (3 * w.t) i) = false
      unfold sec; split <;> first | rfl | (rename_i e; injection e; try omega)
    · show z ∈ (dWit (.s v)).words
      have : (dWit (.s v)).Cl (· ∈ (dWit (.s v)).words) := fun _ => id
      generalize (dWit (.s v)).words = l at this ⊢
      unfold dWit at this; open Key in cl_simp at this
      exact this.2.1 z (bl ▸ mz)

/-- where game reprove is met and the shield is planned with an empty position, delegAll is lost -/
theorem deleg_ofC {mde} (hv : P.vt.on = false) (nf : ∀ a b, sec (Hs.Nf (val symOps) a b) = false) (rp : LedgerRules.Solo (nodeC P Hs em) mde .reprove)
    (t : (run env (World.start _) (depositMoves (nodeC P Hs em Term symOps))).any (readyD (fun p => p) mde) = true) :
    ¬ LedgerRules.Solo (nodeC P Hs em) mde .delegAll := fun h => by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  simp only [readyD, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, bne_iff_ne] at t
  obtain ⟨⟨f, t0⟩, x, hx, ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, c, hc, z, mz, sz⟩ := t
  have hn : w.nodes[0]? = some _ := pre_get (run_ok inv_start r).1.le.nodes rfl
  have won : ∀ g, winAt env w 0 _ g = true → win mde env w g = true := fun g a => Bool.and_eq_true_iff.2
    ⟨by rw [f, (fair_fair0 f).1]; simp, List.any_eq_true.2 ⟨(_, 0), List.mem_zipIdx_iff_getElem?.2 hn, a⟩⟩
  cases e : (step env w (.prove 0 0 0 x.req.cap 0 [])).bind fun w' => tryMine env w' 0 [w.packs.length] with
  | none =>
    refine Bool.eq_false_iff.1 (rp _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx, ?_⟩))
    have d : 0 ∈ diskIds w x.p := by simp [diskIds]
    simp only [t1, t2, t3, t4, t5, hn, bne_iff_ne.2 t6, List.zipIdx_cons, List.zipIdx_nil, List.any_cons, List.any_nil, List.all_nil,
      List.map_nil, Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and,
      Bool.or_false]
    exact List.any_eq_true.2 ⟨0, d, by rw [e]; rfl⟩
  | some b =>
    obtain ⟨x', k, _, _, _, a, _, ⟨st, _, _, pr, _⟩, _⟩ := (prove_mine hn rfl hn).1 e
    cases hx.symm.trans a
    obtain ⟨y, pr', q⟩ := Option.map_eq_some_iff.1 pr
    cases q
    obtain ⟨cs, hc⟩ := List.head?_eq_some_iff.1 hc
    obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (List.isEmpty_eq_false_iff.1 t8)
    obtain ⟨s, v, m, bl⟩ := prove_s pr' hc hu
    refine Bool.eq_false_iff.1 (h _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx,
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨t1, t2⟩, Bool.or_eq_true_iff.2 (.inr ((Option.any_eq_true _ _).2
        ⟨_, pr, List.any_eq_true.2 ⟨_, m, (Bool.not_eq_true' _).mpr (Bool.and_eq_false_iff.2 (.inl (Bool.eq_false_iff.2 fun g => ?_)))⟩⟩))⟩⟩))
    have op : Key.Open symOps P Hs (sec · = false) := ⟨fun _ _ t => sec_tag ⟨t.2.1, t.2.2.1⟩,
      fun _ _ => by unfold sec; split <;> first | rfl | (rename_i e; cases e), fun _ _ _ => rfl, fun _ => rfl, nf,
      fun on => nomatch hv.symm.trans on⟩
    refine Bool.eq_false_iff.1 (sec_known (all_app (all_app (job (low := fun _ => 0) (ss := []) op hv t7 fun _ => rfl) fun _ m => absurd m List.not_mem_nil)
      (List.forall_mem_map.2 fun i _ => ?_)) (can_iff.1 g z ?_)) sz
    · show sec (.coin (3 * w.t) i) = false
      unfold sec; split <;> first | rfl | (rename_i e; injection e; try omega)
    · show z ∈ (dWit (.s v)).words
      have : (dWit (.s v)).Cl (· ∈ (dWit (.s v)).words) := fun _ => id
      generalize (dWit (.s v)).words = l at this ⊢
      unfold dWit at this; open Key in cl_simp at this
      exact this.2.1 z (bl ▸ mz)

end LedgerRules.ChainCircuits.Late
