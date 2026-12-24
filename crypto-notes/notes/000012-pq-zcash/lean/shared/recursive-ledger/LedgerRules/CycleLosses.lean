import LedgerRules.StandardPrivacy
import LedgerRules.UnfoldedShapeLost
import LedgerRules.RecursiveGamesMet
import LedgerRules.FirstEpochKernelForm
/-! Losses at the standard setting: on the cycle the mempool reads an anchor's block; both cores lose each of the four notions;
    with folded change the chain tells where a second output went. -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option Elab.async false
namespace LedgerRules.Lost.Cycle
open LedgerRules.ChainCircuits
variable {P : Par} {two em : Bool} {R : Nat}
def readyP (mde : Mode) (A : List Ev → Bool) (L : Leak) (w : World (designV P two R em Term symOps)) : Bool :=
  fair mde w && !taped w && w.packs.length == 0 && (w.nodes[1]?).any fun n => (w.nodes[0]?).any fun g => n.path == [1, 0] &&
    ancAt P two R Term.lt n.chain n.chain.length == some 1 &&
    ([true, false].all fun ok => A (evs 0 (tagEpoch _ g) ok w.ev) && A (evs 1 (tagEpoch _ n) true w.ev) &&
      L [.pool] (evs 1 (tagEpoch _ n) true w.ev) = L [.pool] (evs 0 (tagEpoch _ g) ok w.ev)) &&
    (w.plan? 0).any fun x => x.alone && x.txid.isSome && !(approval x).isEmpty && due (envP Term.lt) w x n && x.req.cap == 2 &&
      x.req.ins.isEmpty && x.req.ext.coin != 0
/-- prove at depth dp above block 1 and send to the pool -/
theorem last {lt} {w : World (designV P two R em Term (symOps lt))} {d dp an : Nat} {n na} (z : w.packs.length = 0)
    (hn : w.nodes[1]? = some n) (ha : n.path[dp]? = some an) (hna : w.nodes[an]? = some na) : ∃ u v,
    step (envP lt) w (.prove 0 d 1 2 dp []) = some u ∧ step (envP lt) u (.send 0 [.pool]) = some v ∧
    v.ev.reverse = evs an (tagEpoch _ na) (u.pack? 0).isSome w.ev ∧ v.view.tail = .nil :: w.view ∧
    (∀ mde, fair mde v = fair mde w) ∧ taped v = taped w ∧ ∀ i, ancN (Doc.cons i (.list (v.view.map (·.wire lt)))).skel =
      (u.pack? 0).bind fun _ => ancAt P two R lt n.chain (n.chain.length - dp) := by
  obtain ⟨u, o, s, e1, _, _, _, e5, _, e6, h⟩ := step_prove (E := envP lt) (r := 0) (d := d) (f := 2) hn ha hna
  obtain ⟨v1, v2⟩ := prove_ev s hn ha hna
  have pk : u.pack? 0 = o := by rw [World.pack?, e6, List.length_eq_zero_iff.1 z]; rfl
  obtain ⟨v, s'⟩ : ∃ v, step (envP lt) u (.send 0 [.pool]) = some v := ⟨_, ite_eq_right (by simp [e6])⟩
  obtain ⟨g1, g2, g3, a, y, g4, g5⟩ := send_ev rfl s'
  have tp : taped v = taped w := by simp only [taped, g1, v2, List.any_cons, Bool.false_or]
  rw [z] at v2
  refine ⟨u, v, s, s', by rw [g1, v2]; rfl, by rw [g4, v1]; rfl, fun mde => ?_, tp, fun i => ?_⟩
  · simp only [fair, fair0, tp, seedsOn, plansOf, World.planL, g1, v2, g2, g3, e1, e5, List.all_cons, Bool.true_and]
  rw [g4]; rw [pk] at g5 ⊢
  cases o with
  | none => cases g5; rfl
  | some k =>
    obtain ⟨_, _, _, rfl⟩ := g5
    obtain ⟨_, _, _, ⟨_, _, _, pr, _⟩, _⟩ := (h k).1 rfl
    obtain ⟨y, e, q⟩ := Option.map_eq_some_iff.1 pr
    obtain ⟨an', b, e⟩ := Option.bind_eq_some_iff.1 e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    cases e
    refine Eq.trans ?_ (congrArg (Option.map _) b).symm
    rw [← (Prod.mk.inj q).1]
    show ancN (Doc.skel (.cons _ (.cons (.cons _ (.cons _ (.cons _ (.cons (.set (.list (List.mergeSort [_] _))) _)))) _))) = _
    rw [List.mergeSort_singleton]; rfl

theorem pool_of {mde A L} (rp : Meets (designV P two R em) mde .reprove)
    (t : (run (envP Term.lt) (World.start _) (first (designV P two R em Term symOps))).any (readyP mde A L) = true) :
    ¬ PrivOn (designV P two R em) mde A L := fun h => by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  simp only [readyP, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_iff, bne_iff_ne,
    beq_iff_eq, decide_eq_true_eq] at t
  obtain ⟨⟨⟨f, tp⟩, z⟩, n, hn, g, hg, ⟨⟨pa, an⟩, lk⟩, x, hx, ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t7⟩, t5⟩, t6⟩ := t
  obtain ⟨u, v, s1, s2, e1, w1, f1, k1, a1⟩ := last (d := 0) (dp := 0) z hn (by rw [pa]; rfl) hn
  obtain ⟨u', v', s1', s2', e1', w1', f1', k1', _⟩ := last (d := 0) (dp := 1) z hn (by rw [pa]; rfl) hg
  have ok : (u.pack? 0).isSome = true := by
    cases e : (step (envP Term.lt) w (.prove 0 0 1 2 0 [])).bind fun w' => tryMine (envP Term.lt) w' 1 [w.packs.length] with
    | none =>
      refine (Bool.eq_false_iff.1 (rp _ _ _ _ w ord r) (Bool.and_eq_true_iff.2 ⟨f, List.any_eq_true.2
        ⟨(_, 1), List.mem_zipIdx_iff_getElem?.2 hn, List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx, ?_⟩⟩⟩)).elim
      unfold envP at t4 e
      simp only [t1, t2, t3, t4, t5, t7, pa, hn, bne_iff_ne.2 t6, List.zipIdx_cons, List.any_cons, List.any_nil, List.all_nil,
        List.map_nil, Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and,
        Bool.or_false]
      exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨0, by simp [diskIds], by rw [e]; rfl⟩))
    | some b =>
      rw [s1, Option.bind_some, z] at e
      obtain ⟨_, _, _, _, _, k, _⟩ := tryMine_one.1 e
      rw [k]; rfl
  rw [ok] at e1
  have lk := lk (u'.pack? 0).isSome (by cases (u'.pack? 0).isSome <;> simp)
  have rn : ∀ {a b u v}, step (envP Term.lt) w a = some u → step (envP Term.lt) u b = some v →
      run (envP Term.lt) (World.start _) (first _ ++ [a, b]) = some v := fun a b => by
    unfold run at r ⊢; simp only [List.foldlM_append, r, List.foldlM_cons, List.foldlM_nil, a, b, Option.bind_eq_bind, Option.bind_some]; rfl
  obtain ⟨q, act, _, _, o, _⟩ := (h _ _ ⟨_, ord, _, v, rn s1 s2⟩ ⟨_, ord, _, v', rn s1' s2'⟩
    (by simp only [Play.good, Play.x, e1, f1, k1, f, tp, lk.1.2]; rfl) (by simp only [Play.good, Play.x, e1', f1', k1', f, tp, lk.1.1]; rfl)
    (by simp only [Play.x, e1, e1', lk.2]; exact Obs.Iso.refl _)).1
    (by simp only [Play.seen, List.drop_one, w1, w1']; exact ⟨rfl, fun _ _ _ _ => ⟨.rfl, rfl⟩⟩)
  obtain ⟨lt, od, ms, y, rq⟩ := q
  have ev := List.reverse_inj.1 (List.map_reverse.symm.trans ((congrArg Prod.fst act).trans
    ((congrArg (List.map Ev.req) e1').trans List.map_reverse)))
  have o := (a1 _).symm.trans (congrArg ancN o)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ok
  have ln : ms.length = 6 := (List.length_map _).symm.trans (congrArg (·.2.length) act)
  match ms, ln, rq, o with
  | [_, _, _, _, m, m'], _, rq, o =>
    obtain ⟨_, c1, rq⟩ := run_cons rq
    obtain ⟨_, c2, rq⟩ := run_cons rq
    obtain ⟨_, c3, rq⟩ := run_cons rq
    obtain ⟨y4, c4, rq⟩ := run_cons rq
    obtain ⟨y5, c5, rq⟩ := run_cons rq
    obtain ⟨_, c6, rq⟩ := run_cons rq
    cases rq
    have i := (step_ok (step_ok (step_ok (step_ok inv_start c1).inv c2).inv c3).inv c4).inv
    cases was c6 ev
    rw [(send_ev rfl c6).1] at ev
    obtain ⟨z', d, dp, n', rfl, b1, b2⟩ := was c5 (List.tail_eq_of_cons_eq ev)
    obtain ⟨_, wc⟩ := i.node _ _ b1
    obtain ⟨g', wg, ch, _⟩ := wc.down b2
    have : n'.chain.length - dp = 0 := by
      rw [← List.length_drop, ← ch]
      generalize List.drop dp _ = l, e : 0 = j at wg
      cases wg with
      | nil => rfl
      | cons _ lt => omega
    obtain ⟨_, _, j1, j2, _, _, _, _, j⟩ := last (d := d) z'.symm b1 b2 wg.at
    cases c5.symm.trans j1; cases c6.symm.trans j2
    have o := o.trans (j _)
    rw [hk, this, Nat.sub_zero, an] at o
    obtain ⟨_, _, o⟩ := Option.bind_eq_some_iff.1 o.symm
    cases (anc0 n'.chain).symm.trans o

/-- on runs in which nothing is revealed and no hostile host presses -/
theorem pool_anchor (mde) : let s := SettingsGames.stdSetting; let D := SettingsPrivacy.V s
    ¬ PrivOn D mde (fun x => admBase s.decl x && quiet x) (leakBaseD s.decl) ∧ ¬ PrivOn D mde (fun x => admPlus x && quiet x) (leakBasePlus s.decl) :=
  have r := (SettingsGames.rec_games SettingsGames.stdSetting mde .reprove (by decide)).1
  ⟨pool_of r (by cases mde <;> decide +kernel), pool_of r (by cases mde <;> decide +kernel)⟩
end LedgerRules.Lost.Cycle
namespace LedgerRules.TakenNotions
open LedgerRules.ChainCircuits
abbrev std := SettingsGames.stdSetting
theorem law (s : SortingForm.Sw) : Nonempty (Law symOps s.par (hGap s.par s.two s.rows)) := ⟨hGap_law symOps s.two s.ok.ok _ (Safe.ord_of ord) (numInj_sym _) s.ok.lag⟩
/-- pair on the runs sent -/
def sentPair (c : Core Term) (A : List Ev → Bool) : Bool := (run (symEnv accts [.pool]) (World.start c) (sent c true)).any fun w => (run (symEnv accts [.pool]) (World.start c) (sent c false)).any fun v =>
  [w, v].all (fun u => fair .fresh u && !taped u && A u.ev.reverse) && (sent c true ++ sent c false).all (·.input == .nil) && (sent c true).length == (sent c false).length &&
    shape [.pool] w.ev.reverse == shape [.pool] v.ev.reverse && w.view.tail == v.view.tail && ends [.pool] (v.ev.map Ev.req) && match w.view with | .cons _ (.cons ..) :: _ => true | _ => false
/-- each of the four, on one pair of honest runs -/
theorem each_lost : ∀ D ∈ [SettingsPrivacy.N std, SettingsPrivacy.V std], let t := taken std.decl
    ¬ LInd D t ∧ ¬ NotePriv D t ∧ ¬ NotePrivOOB D t ∧ ¬ SpendUnlink D t := by
  obtain ⟨l⟩ := law std
  have n : ∀ A, sentPair (Fast.quickN symOps std.par true (hGap std.par std.two std.rows)) A = true → ¬ PrivOn (SettingsPrivacy.N std) .fresh A shape := fun A h =>
    lost [.pool] _ _ ground (a := sent _ true) (b := sent _ false) (by rw [← Fast.quickN_eq _ _ _ _ l] at h; exact h)
  have v : ∀ A, sentPair (Fast.quickV symOps std.par true (hGap std.par std.two std.rows)) A = true → ¬ PrivOn (SettingsPrivacy.V std) .fresh A shape := fun A h =>
    lost [.pool] _ _ (fun lt ks d ch q co => ground (P := std.par) (Hs := hGap std.par std.two std.rows) (em := true) (cap := none) lt ks d ch q co) (a := sent _ true) (b := sent _ false) (by rw [← Fast.quickV_eq _ _ _ _ l] at h; exact h)
  simp only [List.forall_mem_cons]
  refine ⟨⟨n _ ?_, n _ ?_, n _ ?_, n _ ?_⟩, ⟨v _ ?_, v _ ?_, v _ ?_, v _ ?_⟩, nofun⟩ <;> decide +kernel
end LedgerRules.TakenNotions
namespace LedgerRules.Own.Standard
open LedgerRules.ChainCircuits LedgerRules.Criterion List
theorem lost_of {D mde A L accts roles} {B} (o : PassiveSlot.OblAtO D (fun _ => True) B accts roles) (p q : Play D accts roles) (lt : p.lt = q.lt) (g : p.good mde A = true) (g' : q.good mde A = true)
    (nd : q.good .fresh B = true) (l : L roles p.x = L roles q.x) (s : p.seen 1 = q.seen 1) (z : (p.seen 1).words = [])
    (n : (p.w.view.flatMap Doc.words).length ≠ (q.w.view.flatMap Doc.words).length) : ¬ PrivOn D mde A L := fun h => by
  obtain ⟨r, a, _, _, e⟩ := (h accts roles p q g g' (l ▸ Obs.Iso.refl _)).1 (s ▸ lt ▸ oeq_refl)
  obtain ⟨_, u, od⟩ := oeq_iff.1 e
  have m := (oeq_pr e).mono (R' := C2 (Z (p.seen 0) (r.seen 0))) fun _ _ _ _ => .base
  generalize Z (p.seen 0) (r.seen 0) = S at u od m
  have k : PR (C2 S) (p.seen 1) (r.seen 1) ∧ (p.w.view.flatMap Doc.words).length = (r.w.view.flatMap Doc.words).length := by
    simp only [Play.seen, drop_zero, drop_one] at m ⊢
    cases m with | cons i m =>
    refine ⟨.cons i ?_, by rw [← wlen p.lt, ← wlen r.lt]; exact skel_len (pr_iff.1 m).1⟩
    generalize p.w.view = v at m; generalize r.w.view = v' at m
    cases v <;> cases v' <;> cases m <;> first | exact .nil | assumption
  have := (o q r trivial trivial nd a.symm (s ▸ (k.1.mono fun _ x => nomatch z ▸ x).eq) (s ▸ lt ▸ oeq_of u od k.1)).2
  exact n (by rw [k.2, ← wlen Term.lt, ← this, wlen])
abbrev s : SortingForm.Sw := ⟨false, true, true, true⟩
/-- a deposit that pays (1, 0) and, if j = 0, (0, 0), else (1, 1), mined; the change key is (0, 0) -/
def ms {c : Core Term} (j : Nat) : List (Move c) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (1, 0), 4, 0), (if j = 0 then .acct (0, 0) else .acct (1, 1), 3, 0)], pub := -9, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 1 0 [], .mine 0 [0]]
def runs (c : Core Term) : Bool := (run (symEnv accts []) (World.start c) (ms 0)).any fun w => (run (symEnv accts []) (World.start c) (ms 1)).any fun w' =>
  [w, w'].all (fun u => fair .fresh u && !taped u && ((taken s.decl u.ev.reverse && inNotePriv u.ev.reverse) && SettingsPrivacy.cut noDisk u.ev.reverse) && u.view.tail == [.nil, .nil, .nil, .nil]) &&
  shape [] w.ev.reverse == shape [] w'.ev.reverse && (w.view.flatMap Doc.words).length != (w'.view.flatMap Doc.words).length
theorem folded_lost : ¬ NotePriv (SettingsPrivacy.V s) (taken s.decl) := by
  obtain ⟨l⟩ := TakenNotions.law s
  have h : runs (SettingsPrivacy.V s Term symOps) = true := by
    rw [show SettingsPrivacy.V s Term symOps = _ from Fast.quickV_eq _ _ _ _ l]; simp only [runs, PlayExamples.beq_sameDoc]; decide +kernel
  obtain ⟨w, a, h⟩ := (Option.any_eq_true ..).1 h; obtain ⟨w', b, h⟩ := (Option.any_eq_true ..).1 h
  simp only [all_cons, all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨x, y⟩, e⟩, n⟩ := h
  refine lost_of (SettingsPrivacy.open_ s accts [] _ (.tail _ (.head _))).1 ⟨_, PlayExamples.ord, _, w, a⟩ ⟨_, PlayExamples.ord, _, w', b⟩ rfl
    (by simp only [Play.good, Play.x, x.1, Bool.and_self, Bool.true_and, Bool.and_true]; rfl) (by simp only [Play.good, Play.x, y.1, Bool.and_self, Bool.true_and, Bool.and_true]; rfl)
    (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 y.1.1, rfl⟩, Bool.and_eq_true_iff.2 y.1.2.2⟩) e ?_ ?_ n <;> simp only [Play.seen, drop_one, x.2, y.2] <;> rfl
end LedgerRules.Own.Standard
#print axioms LedgerRules.Lost.Cycle.pool_anchor
#print axioms LedgerRules.TakenNotions.each_lost
#print axioms LedgerRules.Own.Standard.folded_lost
