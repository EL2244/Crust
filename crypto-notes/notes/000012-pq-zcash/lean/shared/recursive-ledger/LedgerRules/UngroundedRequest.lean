import LedgerRules.GameCriterion
import LedgerRules.NodeCore
import LedgerRules.TwoOrderRuns
import LedgerRules.CountFromMatching
import LedgerRules.DesignLaws
import LedgerRules.TermOrder
/-! The four notions on 'taken' are lost to the letter: the design refuses a request without ground (no input, no coin) that the tally takes. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.TakenNotions
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
section
variable {c : Core Term} {E : Env Term} {u v : World c}
def Re (E : Env Term) (v : World c) (l : List Ev) : Prop := (∃ ms, run E (World.start c) ms = some v) ∧ v.ev.map Ev.req = l
theorem back {e l} (h : Re E v (e :: l)) : ∃ u m, Re E u l ∧ step E u m = some v ∧ Tells E u m e := by
  obtain ⟨⟨ms, r⟩, g⟩ := h
  rcases List.eq_nil_or_concat ms with rfl | ⟨ms, m, rfl⟩
  · cases r; cases g
  · rw [run, List.concat_eq_append, List.foldlM_append] at r
    obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.1 r; obtain ⟨_, s, b⟩ := run_cons b; cases b
    obtain ⟨_, _, x, _, t⟩ := step_said s; rw [x] at g; cases g; exact ⟨u, m, ⟨⟨ms, a⟩, rfl⟩, s, t⟩
variable (gr : ∀ ks d ch (q : Req c.Note Term) co, q.ins = [] → q.ext.coin = 0 → c.part ks d ch q co = none)
include gr
theorem dead {r p t o pub cap chg mm len ex hk tp od l} (z : ex.coin = 0) (h : Re E v (.join r [] 0 od false :: .plan r p t [] o pub cap chg mm len ex hk tp false :: l)) : v.plan? r = none := by
  obtain ⟨u, m, h, s, t⟩ := back h; obtain ⟨w, m', _, s', t'⟩ := back h
  have k : u.plan? r = none := by
    cases m' <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t'
    obtain ⟨_, t'⟩ := t'; injection t' with a _ _ b _ _ _ _ _ _ d; subst a d
    nx s'; nx s'; nx s'; nx s'
    simp only [← b, List.mapM_nil, Option.pure_def] at s'; rw [gr _ _ _ _ _ rfl z] at s'; cases s'; simp [World.plan?, World.emit]
  cases m <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t
  injection t with a; subst a; nx s
  simp only [k, Option.bind_eq_bind, Option.bind_none, Option.toList_none, List.flatMap_nil, List.foldl_nil] at s; cases s
  show (List.set u.plans r none)[r]?.join = none; rw [List.getElem?_set_self']; cases u.plans[r]? <;> rfl
/-- the run ends by showing an output of a request without ground, or by sending its proof to the coalition -/
def ends (C : List Role) : List Ev → Bool
  | .reveal (.note (.out r _)) :: .join a [] 0 _ false :: .plan b _ _ [] _ _ _ _ _ _ x _ _ false :: _ => a == r && b == r && x.coin == 0
  | .send k rs :: .prove j r _ _ _ _ _ false :: .press d _ false :: .join a [] 0 _ false :: .plan b _ _ [] _ _ _ _ _ _ x _ _ false :: _ =>
    a == r && b == r && x.coin == 0 && d == r && j == k && rs.any C.contains
  | _ => false
def zero : Doc Unit → Bool | .cons _ (.cons (.n 0) _) | .cons _ (.cons (.cons _ (.n 0)) _) => true | _ => false
theorem shows {l lt i} (h : Re E v l) (e : ends E.roles l = true) : zero (Doc.cons i (.list (v.view.map (·.wire lt)))).skel = true := by
  unfold ends at e; split at e <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at e
  · obtain ⟨⟨rfl, rfl⟩, z⟩ := e; obtain ⟨u, m, h, s, t⟩ := back h; have k := dead gr z h
    cases m <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t
    cases t; cases s; simp only [noteAt, k]; rfl
  · obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, z⟩, rfl⟩, rfl⟩, y⟩ := e
    obtain ⟨u, m, h, s, t⟩ := back h; obtain ⟨u1, m1, h, s1, t1⟩ := back h; obtain ⟨u2, m2, h, s2, t2⟩ := back h; have k := dead gr z h
    cases m2 <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t2
    cases t2; have s2 := (ite_none s2).2; rw [k] at s2; cases s2
    cases m1 <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t1
    obtain ⟨_, _, _, _, _, t1⟩ := t1; cases t1; nx s1; nx s1; nx s1; nx s1
    erw [k] at s1; cases s1
    cases m <;> simp only [Tells, reduceCtorEq, and_false, exists_false, exists_const] at t
    cases t; cases ite_none' s
    have y : sees E _ = true := y
    simp only [World.pack?, World.emit, List.getElem?_concat_length, shown, y]; rfl
end
theorem ord : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
  cases h : a.slt b; cases g : b.slt a
  · exact .inl (Term.slt_total a b h g)
  · exact .inr (.inr g)
  · exact .inr (.inl h)⟩
def accts : List Acct := [(0, 0), (1, 0)]
variable {D : Design} (C : List Role) (A : List Ev → Bool) (L : Leak)
def pair (a b : List (Move (D Term symOps))) : Bool := (run (symEnv accts C) (World.start _) a).any fun w => (run (symEnv accts C) (World.start _) b).any fun v =>
  [w, v].all (fun u => fair .fresh u && !taped u && A u.ev.reverse) && (a ++ b).all (·.input == .nil) && a.length == b.length && L C w.ev.reverse == L C v.ev.reverse &&
    w.view.tail == v.view.tail && ends C (v.ev.map Ev.req) && match w.view with | .cons _ (.cons ..) :: _ => true | _ => false
theorem lost (gr : ∀ lt ks d ch q co, q.ins = [] → q.ext.coin = 0 → (D Term (symOps lt)).part ks d ch q co = none) {a b} (t : pair (D := D) C A L a b = true) :
    ¬ PrivOn D .fresh A L := fun h => by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true ..).1 t; obtain ⟨v, r', t⟩ := (Option.any_eq_true ..).1 t
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.forall_mem_append] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨x, y⟩, i⟩, n⟩, l⟩, s⟩, e⟩, z⟩ := t
  have g : ∀ {a w} r, (∀ m ∈ a, Move.input m = .nil) → (fair .fresh w = true ∧ (!taped w) = true) ∧ A w.ev.reverse = true → (⟨_, ord, a, w, r⟩ : Play D accts C).good .fresh A = true := fun r i x => by
    simp only [Play.good, Play.x, x, Play.named, Bool.and_true, Bool.true_and]
    exact Bool.and_eq_true_iff.2 ⟨rfl, List.all_eq_true.2 fun m q => by split; rw [i _ q]; rfl; rfl⟩
  obtain ⟨q, act, _, _, o, _⟩ := (h _ _ _ _ (g r i.1 x) (g r' i.2 y) (by simp only [Play.x, l]; exact Obs.Iso.refl _)).1 (by
    simp only [Play.seen, List.drop_one, s, List.map_congr_left i.1, List.map_congr_left i.2, List.map_const', n]; exact oeq_refl)
  have := shows (gr q.lt) (lt := q.lt) (i := .list (q.ms.map Move.input ++ [])) ⟨⟨_, q.ok⟩, List.reverse_inj.1 (List.map_reverse.symm.trans ((congrArg Prod.fst act).trans List.map_reverse))⟩ e
  replace this : zero (q.seen 0).skel = true := this
  rw [← o, Play.seen] at this; split at z
  · rename_i k; simp only [k] at this; cases this
  · cases z
theorem ground {P Hs em cap} (lt ks d ch q co) (a : q.ins = []) (b : q.ext.coin = 0) : (node P Hs em cap Term (symOps lt)).part ks d ch q co = none := by
  refine congrArg (Option.map _) (congrArg (Option.bind · _) (?_ : draft .. = none))
  simp only [draft, a, b, Option.isSome_none, Bool.false_eq_true, ite_true, ite_false, Option.bind_eq_bind]
  exact Option.bind_fun_none _
/-- a zero output to (1, 0), from a coin or from nothing; the note is shown -/
def oob (c : Core Term) (k : Nat) : List (Move c) := [.plan 0 0 0 { ins := [], outs := [(.acct (1, 0), 0, 0)], pub := -k, cap := k, chg := .acct (0, 0), ext := { coin := k } } 0,
  .join 0 [] [], .reveal (.note (.out 0 0))]
/-- NotePrivOOB, hence Notions, at the 16 standard settings -/
theorem not_notions (two own win four : Bool) : ¬ Notions (node { (if two then Par.stdTwo else Par.stdLag) with own, win := if win then 2 else 0, C := if four then 4 else 3 }
    (hGap { (if two then Par.stdTwo else Par.stdLag) with own, win := if win then 2 else 0, C := if four then 4 else 3 } two (if four then 16400 else 12300)) true none) laxK :=
  fun h => lost [] _ _ ground (a := oob _ 2) (b := oob _ 0) (by cases two <;> cases own <;> cases win <;> cases four <;> decide +kernel) h.2.2.1
/-- a mined note is spent at fee 0, or two zero outputs come from nothing; the proof goes to the pool -/
def sent (c : Core Term) (b : Bool) : List (Move c) := [.plan 0 0 0 { ins := [], outs := [(.acct (1, 0), 5, 0)], pub := -5, cap := 0, chg := .acct (0, 0), ext := { coin := 2 } } 0,
  .join 0 [] [], .press 0 [], .prove 0 0 0 0 0 [], .mine 0 [0], .credit (1, 0) (.out 0 0) 0 1,
  .plan 1 0 1 { ins := if b then [((1, 0), .out 0 0)] else [], outs := if b then [(.acct (0, 0), 5, 0)] else [(.acct (0, 0), 0, 0), (.acct (0, 0), 0, 0)], pub := 0, cap := 0, chg := .acct (1, 0), memo := 1 } 0,
  .join 1 [] [], .press 1 [], .prove 1 0 1 0 0 [], .send 1 [.pool]]
set_option maxRecDepth 2000000 in
/-- each of the four, on a run that shows no note; standard dials but 40 read rows -/
theorem not_four : let D := node .stdFour (hGap .stdFour false 40) true none; let t := taken { lag := 512, lax := laxK }
    ¬ LInd D t ∧ ¬ NotePriv D t ∧ ¬ NotePrivOOB D t ∧ ¬ SpendUnlink D t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact lost [.pool] _ _ ground (a := sent _ true) (b := sent _ false) (by decide +kernel)
end LedgerRules.TakenNotions
#print axioms LedgerRules.TakenNotions.not_notions
#print axioms LedgerRules.TakenNotions.not_four
