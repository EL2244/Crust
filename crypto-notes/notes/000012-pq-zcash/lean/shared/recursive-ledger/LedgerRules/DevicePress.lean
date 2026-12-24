import LedgerRules.Device
import LedgerRules.CoFundingSafety
import LedgerRules.DefaultMemoEnds
/-! The press against pressFB and the games' device; its screen. -/
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {A : Tab W} {d : Nat} {sd : W} {R : Reads W} {one sole : R.Sec → Bool} {tab : List BrRow}
  {ys : List (Payee W)} {c : Card W} {en : W} {ln : Option Nat} {own : Bool} {x : Option R.Sec} {q : SReq W}
theorem gd {b : Prop} [Decidable b] {u} : (guard b : Option Unit) = some u ↔ b := by by_cases b <;> simp_all [guard, failure]
theorem pressK_iff {gs F r} : pressK o A d sd R one sole tab ys gs c en ln own F x = some r ↔ ∃ B, tab.find? (·.par.branch == F.q.hd.branch) = some B ∧
    ((B.par.off (.slot 77) || F.q.ends) && lim o B.par A c && (B.par.off (.slot 78) || B.fits c F.q) && (!B.cc || F.q.hd.full B.par) && (B.par.off (.slot 103) || ln.all (· < A.cap))) = true ∧
    pressF o B.par d sd R one sole (chkK o B.par A ys gs) c en ln own F x = some r.1 ∧ ∃ ps,
    (F.lines o B.par r.1.1.2.2.2.2.1).mapM (pageK o B.par (ys ++ if F.q.conds = [] then [] else gs.map (·.1))) = some ps ∧
    r.2 = .pg (.acct (c.avk o d sd) c.label c.t.toNat c.n) :: ps.flatten ++ r.1.1.1.chg.toList.map (fun n => .pg (.own (n.v - .ofNat r.1.1.1.cap) (F.mine o B.par c ln))) ++
      F.info o B.par r.1.1.2.2.2.2.1 (r.1.1.2.2.2.2.2.map (·.2)) (laneKeys ln own) := by
  simp only [pressK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, gd]
  exact ⟨fun ⟨B, a, _, b, _, u, _, v, e⟩ => e ▸ ⟨B, a, b, u, _, v, rfl⟩, fun ⟨B, a, b, u, _, v, e⟩ => ⟨B, a, (), b, _, u, _, v, Prod.ext rfl e.symm⟩⟩
/-- The co-funding theorems apply; when no switch is off, the approval ends, the account is below the cap, a wide account fits -/
theorem pressK_F {gs F r} (h : pressK o A d sd R one sole tab ys gs c en ln own F x = some r) : ∃ B ∈ tab, B.par.branch = F.q.hd.branch ∧
    pressF o B.par d sd R one sole (chkK o B.par A ys gs) c en ln own F x = some r.1 ∧
    pressFB o d sd R one sole (tab.map (·.par, true)) (chkK o · A ys gs) c en ln own F x = some r.1 ∧
    ((∀ k, B.par.off k = false) → F.q.ends = true ∧ lim o B.par A c = true ∧ B.fits c F.q = true ∧ (B.cc = true → F.q.hd.full B.par = true)) := by
  obtain ⟨B, a, b, u, _⟩ := pressK_iff.1 h
  simp only [Bool.and_eq_true] at b; replace b := b.1
  refine ⟨B, mem_of_find?_eq_some a, by simpa using find?_some a, u, ?_, fun on => by simp only [on, Bool.false_or] at b; exact ⟨b.1.1.1, b.1.1.2, b.1.2, fun e => by simpa [e] using b.2⟩⟩
  simp only [pressFB, find?_map, Function.comp_def, a, Option.map_some, Option.filter, Bool.true_and, b.1.1.1, if_true, Option.bind_some, u]
theorem chkK_F {gs au vr F ls} : chkK o P A ys gs au vr F = some ls ↔ ∃ V, BranchPress.pick o (row A) F.q.hd = some (V, true) ∧ V.chkF o P ys gs au vr F = some ls := by
  simp only [chkK, BranchPress.pick, Option.bind_eq_some_iff, Option.filter_eq_some_iff]
  exact ⟨fun ⟨⟨V, _⟩, ⟨a, rfl⟩, b⟩ => ⟨V, a, b⟩, fun ⟨V, a, b⟩ => ⟨_, ⟨a, rfl⟩, b⟩⟩
theorem chk_solo {gs au vr l ls} (e : q.conds = []) : chkK o P A ys gs au vr ⟨q, [], none, l⟩ = some ls ↔
    (∃ V, BranchPress.pick o (row A) q.hd = some (V, true)) ∧ chkB o P (row A) ys au vr q = some ls := by
  have k : ∀ V : Vs W, V.chkF o P ys gs au vr ⟨q, [], none, l⟩ = V.chk o P ys au vr q := fun V => by
    cases p : V.s.parse o q.hd.memo
    · simp [Vs.chkF, Vs.chk, p]
    · cases g : V.chk o P ys au vr q <;> simp [Vs.chkF, p, e, g]
  have b : ∀ V, BranchPress.pick o (row A) q.hd = some (V, true) → chkB o P (row A) ys au vr q = V.chk o P ys au vr q := fun V a => by
    unfold BranchPress.pick at a; simp only [chkB, a, Option.bind_eq_bind, Option.bind_some]
  simp only [chkK_F, k]
  exact ⟨fun ⟨V, a, g⟩ => ⟨⟨V, a⟩, (b V a).trans g⟩, fun ⟨⟨V, a⟩, g⟩ => ⟨V, a, (b V a).symm.trans g⟩⟩
variable (on : ∀ k, P.off k = false) (f : q.fee.isSome = true)
include on f
omit on in
theorem tail_solo {l} : (FReq.tail o P ⟨q, [], none, l⟩).2 = toInt q.hd.vbal := by
  obtain ⟨g, f⟩ := Option.isSome_iff_exists.1 f; simp [FReq.tail, f, FReq.sh, FReq.sh?, Sh.y, sgn]
/-- on a request with no opening that holds the change, the device is the games' sign, on whole balanced requests -/
theorem sign_solo {Au chk l y} (e : q.conds = []) : signF o P Au chk sd ⟨q, [], none, l⟩ = some y ↔
    sign o P Au chk sd q = some y ∧ (q.lo = 0 ∧ q.hi = q.hd.As.length) ∧ q.net o P = toInt q.hd.vbal := by
  refine ⟨fun h => ?_, fun h => Safe.signF_whole on h.1 h.2.1 f h.2.2⟩
  have t : signF o P Au chk sd ⟨q, [], none, l⟩ = signF o P Au chk sd ⟨q, [], none, true⟩ := by
    simp only [signF, FReq.cks, all_append, all_cons, tail_solo f, beq_self_eq_true, Bool.or_true]; rfl
  refine ⟨Safe.signF_solo (F := ⟨q, [], none, true⟩) on (t.symm.trans h) e rfl (by simp [f]), ?_⟩
  obtain ⟨k, _⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨g, f⟩ := Option.isSome_iff_exists.1 f
  replace k := (Bool.and_eq_true_iff.1 (all_append ▸ k)).2
  simp only [SReq.net, SReq.chg, f, sumV, SReq.acts, map_map, Function.comp_def]
  simp [FReq.cks, FReq.whole, FReq.sh, FReq.sh?, FReq.paid, FReq.pays, FReq.tail, FReq.outs, Sh.x, Sh.y, sgn, e, f, on, sumV, SReq.acts, Function.comp_def] at k ⊢
  exact ⟨k.2.1, by omega⟩
theorem pressL_iff {chk r} : pressL o P d sd R chk c en ln own q x = some r ↔ ∃ s ls ss, (en = c.tag o d sd ∧ x.all (R.dig · != zero o) = true) ∧ R.surplus o P q.hd x = some s ∧
    chk (c.avk o d sd) (c.view o sd) q = some ls ∧ ls.length = (q.paid o P).length ∧ sign o P byWord (fun _ _ => true) (c.avk o d sd) q = some (q.display o P, ss) ∧
    (c.single || (q.display o P).rest == 0) = true ∧ r = (((q.display o P, ls.map fun y => { y with kept := c.own o P ln q && y.kept }, ss.map fun s => (c.key, s.2)), some (x, s)),
      if x.isSome && (ln.isSome || own) then some (q.hd.m o P) else none) := by
  simp only [pressL, pressN, ChainCircuits.press, Card.ok, on, f, Bool.false_or, Bool.not_false, Bool.true_and, Bool.true_or, if_true, Option.bind_eq_bind, Option.map_eq_some_iff,
    Option.filter_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, gd, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨⟨_, ⟨s, a, rfl⟩, _, ⟨⟨_, b, ls, u, _, v, ⟨D, ss⟩, w, rfl⟩, z⟩, rfl⟩, y⟩, rfl⟩
    cases (Option.ite_none_right_eq_some.1 w).2; exact ⟨s, ls, _, ⟨b, y⟩, a, u, v, w, z, rfl⟩
  · rintro ⟨s, ls, ss, ⟨b, y⟩, a, u, v, w, z, rfl⟩
    exact ⟨_, ⟨⟨_, ⟨s, a, rfl⟩, _, ⟨⟨(), b, ls, u, (), v, _, w, rfl⟩, z⟩, rfl⟩, y⟩, rfl⟩
theorem pressF_iff {chk l r} (e : q.conds = []) : let F : FReq W := ⟨q, [], none, ln.isSome || own⟩
    pressF o P d sd R one sole chk c en ln own ⟨q, [], none, l⟩ x = some r ↔ ∃ s ls ss, ((en = c.tag o d sd ∧ x.all (R.dig · != zero o) = true) ∧ (!F.ln || x.all sole) = true) ∧
    R.surplus o P q.hd x = some s ∧ chk (c.avk o d sd) (c.view o sd) F = some ls ∧ ls.length = (q.paid o P).length ∧
    signF o P byWord (fun _ _ => true) (c.avk o d sd) F = some (q.display o P, ss) ∧ (q.display o P).rest = 0 ∧
    r = ((q.display o P, F.pays o P, F.tail o P, F.fees, ls.map fun y => { y with kept := c.own o P ln q && y.kept }, some (x, s)), ss.map fun s => (c.key, s.2),
      if x.isSome && (ln.isSome || own) then some (q.hd.m o P) else none) := by
  intro F
  have n : (F.fees != []) = true := by obtain ⟨g, f⟩ := Option.isSome_iff_exists.1 f; simp [F, FReq.fees, f]
  have m : ∀ (ls : List (Shown W)) b, ls.length = (q.paid o P).length → ls.mapIdx (fun i y => { y with kept := b && decide (i < (q.paid o P).length) && y.kept }) =
      ls.map fun y => ({ y with kept := b && y.kept } : Shown W) := fun ls b v => ext_getElem (by simp) fun i a _ => by simp at a; simp [← v, a]
  simp only [F] at n
  simp only [pressF, Card.ok, on, n, e, tail_solo f, Bool.false_or, Bool.not_false, Bool.true_and, Bool.true_or, if_true, Option.bind_eq_bind, Option.map_eq_some_iff,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, gd, beq_iff_eq, Bool.and_eq_true, beq_self_eq_true, Bool.or_true, length_nil, Option.toList_none, Nat.add_zero, F]
  constructor
  · rintro ⟨_, b, _, ⟨s, a, rfl⟩, _, _, ls, u, _, v, ⟨D, ss⟩, w, _, z, rfl⟩
    have := ((sign_solo on f e).1 w).2.1
    cases (Option.ite_none_right_eq_some.1 w).2; exact ⟨s, ls, _, b, a, u, v, w, by simpa [FReq.whole, this] using z, by rw [m _ _ v]; simp [FReq.whole, this]⟩
  · rintro ⟨s, ls, ss, b, a, u, v, w, z, rfl⟩
    have := ((sign_solo on f e).1 w).2.1
    exact ⟨(), b, _, ⟨s, a, rfl⟩, (), trivial, ls, u, (), v, _, w, (), by simp [FReq.whole, this, z], by rw [m _ _ v]; simp [FReq.whole, this]⟩
omit f in
theorem whole_shape {chk F r} (h : pressF o P d sd R one sole chk c en ln own F x = some r) (w : F.whole = true) :
    F.q.fee.isSome = true ∧ F.q.conds = [] ∧ F = ⟨F.q, [], none, F.ln⟩ := by
  have : ∃ y, signF o P byWord (fun _ _ => true) (c.avk o d sd) { F with ln := ln.isSome || own } = some y ∧ F.op = [] ∧ (F.q.display o P).rest = 0 := by
    have w' : FReq.whole { F with ln := ln.isSome || own } = true := w
    simp only [pressF, on, Bool.false_or, w', if_true] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h <;>
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨y, a, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, b, _⟩ := Option.bind_eq_some_iff.1 h <;>
      exact ⟨y, a, by simpa using gd.1 b⟩
  obtain ⟨_, a, b, z⟩ := this
  have k := (Option.ite_none_right_eq_some.1 a).1
  have f : F.q.fee.isSome = true := by cases g : F.q.fee; simp [SReq.display, SReq.chg, g] at z; rfl
  simp only [FReq.whole, Bool.and_eq_true, beq_iff_eq] at w
  simp [SReq.cks, FReq.cks, on, filter_cons] at k
  obtain ⟨q, op, tl, l⟩ := F
  refine ⟨f, eq_nil_iff_forall_not_mem.2 fun y m => by grind, ?_⟩
  cases b; cases tl; rfl; simp only [Option.all_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at k; grind
omit on f in
theorem pages_solo {l} {ls : List (Shown W)} (e : q.conds = []) (v : ls.length = (q.paid o P).length) : (FReq.lines o P ⟨q, [], none, l⟩ ls).mapM (pageK o P ys) =
    (((q.display o P).outs.zip ls).mapM (page o P ys)).map (map (map .pg)) := by
  have k : ∀ (u : List (Act W)) (ls : List (Shown W)), ((u.map fun a => (a.nt, (a.nt.v.toNat : Int))).zip (ls.take u.length)).mapM (pageK o P ys) =
      (((u.map (·.nt)).zip ls).mapM (page o P ys)).map (map (map .pg)) := fun u => by
    induction u with
    | nil => exact fun _ => rfl
    | cons a u i => intro ls; cases ls; rfl; simp only [map_cons, length_cons, take_succ_cons, zip_cons_cons, mapM_cons, i, pageK]; cases page o P ys _ <;> cases mapM (page o P ys) _ <;> simp
  simpa [FReq.lines, FReq.pays, e, ← v, FReq.sh, FReq.sh?, Sh.x, SReq.display, SReq.acts, FReq.outs] using k (FReq.outs ⟨q, [], none, l⟩) ls
omit on f
theorem base_solo {F : FReq W} {a ls s ks} {pp : List (List (Page W))} {u : List (Note W)} {g : Note W → Page W} (t : F.tl = none) (e : F.q.conds = []) :
    let ps := Pg.pg a :: (pp.map (map .pg)).flatten ++ u.map (fun n => .pg (g n)) ++ F.info o P ls s ks
    Pg.base ps = a :: pp.flatten ++ u.map g ∧ ∀ M i, approvesK M i [] ps = approves M i (Pg.base ps) := by
  refine ⟨by rw [← map_flatten]; generalize pp.flatten = l; simp [Pg.base, FReq.info, t, e, filterMap_map, Function.comp_def], fun M i => ?_⟩
  rw [approvesK, filter_eq_nil_iff.2, show isPerm ([] : List (Pg W)) [] = true from rfl, Bool.and_true]
  simp [FReq.info, t, e, ← map_flatten]; grind
/-- Whole requests: DefaultFormat.pressB answers with the same display, lines, signatures, lane message and pages; so does the games' sign, balanced -/
theorem pressK_whole {gs F r} (on : ∀ B ∈ tab, ∀ k, B.par.off k = false) (h : pressK o A d sd R one sole tab ys gs c en ln own F x = some r) (w : F.whole = true) :
    let t := ((((r.1.1.1, r.1.1.2.2.2.2.1, r.1.2.1), r.1.1.2.2.2.2.2), r.1.2.2), Pg.base r.2)
    DefaultFormat.pressB o A d sd R (tab.map (·.par)) ys c en ln own F.q x = some t ∧ (∀ M i, approvesK M i [] r.2 = approves M i t.2) ∧
    ∃ B ∈ tab, DefaultFormat.press o B.par A d sd R ys c en ln own F.q x = some t ∧ (∃ V, BranchPress.pick o (row A) F.q.hd = some (V, true)) ∧ F.q.net o B.par = toInt F.q.hd.vbal ∧
      ∃ ss, sign o B.par byWord (fun _ _ => true) (c.avk o d sd) F.q = some (r.1.1.1, ss) ∧ r.1.2.1 = ss.map fun s => (c.key, s.2) := by
  obtain ⟨r, ps⟩ := r
  obtain ⟨B, a, b, u, pp, v, e⟩ := pressK_iff.1 h
  dsimp only at u v e; subst e
  have m := mem_of_find?_eq_some a; replace on := on B m
  obtain ⟨f, e, g⟩ := whole_shape on u w
  obtain ⟨q, _, _, l⟩ := F; cases g
  obtain ⟨s, ls, ss, p1, p2, p3, p4, p5, p6, rfl⟩ := (pressF_iff on f e).1 u
  simp only [Bool.and_eq_true] at b; replace b := b.1
  rw [chk_solo e] at p3; rw [sign_solo on f e] at p5
  rw [if_pos e, append_nil, pages_solo e (by simpa using p4)] at v
  obtain ⟨pp, v', rfl⟩ := Option.map_eq_some_iff.1 v
  intro t
  have z : DefaultFormat.press o B.par A d sd R ys c en ln own q x = some t := by
    simp only [DefaultFormat.press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, gd]
    exact ⟨(), b.1.1.2, _, (pressL_iff on f).2 ⟨s, ls, ss, p1.1, p2, p3.2, p4, p5.1, by simp [p6], rfl⟩, pp, v',
      Prod.ext rfl (((base_solo rfl e).1.trans (by simp only [FReq.mine, w, Bool.not_true, Bool.false_and, Bool.or_false])).symm)⟩
  refine ⟨?_, (base_solo rfl e).2, B, m, z, p3.1, p5.2.2, ss, p5.1, rfl⟩
  simp only [DefaultFormat.pressB, find?_map, Function.comp_def, show tab.find? (·.par.branch == q.hd.branch) = some B from a, Option.map_some, Option.filter,
    show (B.par.off (.slot 77) || q.ends) = true from b.1.1.1, if_true, Option.bind_some, z]
/-- LIVE: what DefaultFormat.press answers on a whole, balanced request that ends and fits, the press answers alike -/
theorem pressK_live {B V t gs l} (a : tab.find? (·.par.branch == q.hd.branch) = some B) (on : ∀ k, B.par.off k = false) (cc : (!B.cc || q.hd.full B.par) = true)
    (h : DefaultFormat.press o B.par A d sd R ys c en ln own q x = some t) (pi : BranchPress.pick o (row A) q.hd = some (V, true)) (w : q.lo = 0 ∧ q.hi = q.hd.As.length)
    (z : (q.display o B.par).rest = 0) (n : q.net o B.par = toInt q.hd.vbal) (k : q.ends = true ∧ B.fits c q = true ∧ ln.all (· < A.cap) = true) (so : (ln.isSome || own) = true → x.all sole = true) :
    ∃ r, pressK o A d sd R one sole tab ys gs c en ln own ⟨q, [], none, l⟩ x = some r ∧ r.1.1.1 = t.1.1.1.1 ∧ r.1.2 = (t.1.1.1.2.2, t.1.2) := by
  obtain ⟨t, _⟩ := t
  obtain ⟨u, pp, v, lm, _⟩ := press_inv h
  have f : q.fee.isSome = true := by cases g : q.fee; simp [SReq.display, SReq.chg, g] at z; rfl
  obtain ⟨s, ls, ss, p1, p2, p3, p4, p5, _, rfl⟩ := (pressL_iff on f).1 u
  have e : q.conds = [] := by
    simpa [on, eq_nil_iff_forall_not_mem] using all_eq_true.1 (Option.ite_none_right_eq_some.1 p5).1 (.slot 5, q.conds.all fun _ => false) (by simp only [SReq.cks, mem_cons, true_or, or_true])
  refine ⟨(_, ?pg), pressK_iff.2 ⟨B, a, by simp only [k, lm, cc, Bool.or_true, Bool.and_self], (pressF_iff on f e).2 ⟨s, ls, ss, ⟨p1, by cases g : (ln.isSome || own); rfl; exact so g⟩, p2,
    (chk_solo e).2 ⟨⟨V, pi⟩, p3⟩, p4, (sign_solo on f e).2 ⟨p5, w, n⟩, z, rfl⟩, pp.map (map .pg), ?_, by dsimp only; exact rfl⟩, rfl, rfl⟩
  rw [if_pos e, append_nil, pages_solo e (by simpa using p4)]; exact congrArg _ v
/-- any request: each output shown has its pages, then its share unless it is paid in full -/
theorem shares {gs F r} (h : pressK o A d sd R one sole tab ys gs c en ln own F x = some r) : ∃ B ∈ tab, ∀ y ∈ F.lines o B.par r.1.1.2.2.2.2.1, ∃ zs l,
    page o B.par zs (y.1.1, y.2) = some l ∧ l.map .pg ++ (if y.1.2 = y.1.1.v.toNat then [] else [.inf .share (if y.2.first then y.2.fp else zero o) [y.1.1.v.toNat, y.1.2]]) <:+: r.2 := by
  obtain ⟨B, a, _, _, pp, v, e⟩ := pressK_iff.1 h
  refine ⟨B, mem_of_find?_eq_some a, fun y m => ?_⟩
  obtain ⟨a, b⟩ := PS.mapM_zip.1 v
  obtain ⟨i, li, rfl⟩ := getElem_of_mem m
  obtain ⟨l, u, z⟩ := Option.map_eq_some_iff.1 (b (_, pp[i]'(a ▸ li)) (mem_iff_getElem.2 ⟨i, by rw [length_zip, a, Nat.min_self]; exact li, getElem_zip⟩))
  refine ⟨_, l, u, e ▸ z ▸ ((((infix_of_mem_flatten (getElem_mem _)).trans (suffix_cons ..).isInfix).trans (prefix_append ..).isInfix).trans (prefix_append ..).isInfix)⟩
/-- and no output that the press pays into is left without a line (length: pressF_inv) -/
theorem lines_all {F : FReq W} {ls} (v : ls.length = (F.q.paid o P).length + F.q.conds.length + F.tl.toList.length) : (F.lines o P ls).map (·.1) = F.pays o P :=
  map_fst_zip (by
    have : (F.q.acts false).length = F.outs.length := length_map _
    simp only [FReq.pays, SReq.paid, length_append, length_map, length_take, length_drop] at v ⊢; omega)
/-- every screen ends with vbal, deadline and range as signed -/
theorem shows {gs F r} (h : pressK o A d sd R one sole tab ys gs c en ln own F x = some r) :
    Pg.inf .life (zero o) (F.q.hd.till.toNat :: (F.q.cells.map fun c => (c.x1.toNat : Int)).min?.toList) ∈ r.2 ∧ ∃ l, Pg.inf .pub F.q.hd.lane (toInt F.q.hd.vbal :: l) ∈ r.2 := by
  obtain ⟨B, _, _, _, _, _, e⟩ := pressK_iff.1 h
  rw [e]; exact ⟨by simp [FReq.info], _, mem_append_right _ (mem_append_right _ (.head _))⟩
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.pressK_F
#print axioms LedgerRules.ChainCircuits.DevicePress.pressK_whole
#print axioms LedgerRules.ChainCircuits.DevicePress.pressK_live
#print axioms LedgerRules.ChainCircuits.DevicePress.shares
