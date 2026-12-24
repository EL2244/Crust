import LedgerRules.StandardPrivacy
import LedgerRules.FirstEpochKernelForm
import LedgerRules.ShownTotal
import LedgerRules.StandardPayment
/-! The classes of the privacy theorems at the standard setting hold runs that differ in what is to stay hidden, under one leak. The kernel plays them. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace LedgerRules.SettingsPrivacy.Pairs
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.SortingForm LedgerRules.Sort LedgerRules.Priv.TallyMatch
def accts : List Acct := [(0, 0), (1, 0), (2, 0), (3, 0)]
section
variable {c : Core Term}
/-- plan r: party p deposits a coin above block t, 60 to party 0 and 30 to party 1 -/
def deposit (r p t : Nat) : List (Move c) :=
  [.plan p 0 t { ins := [], outs := [(.acct (0, 0), 60, 0), (.acct (1, 0), 30, 0)], pub := -92, cap := 2, chg := .acct (p, 0), memo := r, len := 1, ext := { coin := 2 * p + 1 } } 0,
   .join r [] [], .press r [], .prove r 0 t 1 0 []]
/-- plan r above block t, at fee 1. Left: party 0 spends the note x of value 60, 50 to party 2. Right: party 1 spends the note y of value 30, 20 to party 0.
    pad: a fourth action pays 0 to party 3, which stands for the void. -/
def pay (left : Bool) (r t : Nat) (x y : NRef) (pad : Bool) : List (Move c) := let void : List (Payee Term × Nat × Nat) := if pad then [(.acct (3, 0), 0, 0)] else []
  [if left then .plan 0 0 t { ins := [((0, 0), x)], outs := [(.acct (2, 0), 50, 0), (.acct (0, 0), 7, 0)] ++ void, pub := 0, cap := 3, chg := .acct (0, 0), memo := r, len := 1 } 0
   else .plan 1 0 t { ins := [((1, 0), y)], outs := [(.acct (0, 0), 20, 0), (.acct (1, 0), 8, 0)] ++ void, pub := 0, cap := 2, chg := .acct (1, 0), memo := r, len := 1 } 0,
   .join r [] [] (if pad then [2, 0, 3, 1] else [2, 0, 1]), .press r [], .prove r 0 t 1 0 []]
def credits (t : Nat) (x : NRef := .out 0 0) : List (Move c) := [.credit (0, 0) x 0 t, .credit (1, 0) (.out 0 1) 0 t]
/-- the coalition deposits coin k above block t and pays 60 to the key x -/
def hostile (w : World c) (t k : Nat) (x : Term) : Option (c.Note × c.Pack × c.Blk × Steps c) := do
  let n ← w.nodes[t]?; let ks (_ : Acct) := c.pak (.adv 0) 0
  let p ← c.join (← c.part ks c.disk0 n.chain ⟨[], [(x, 60, .adv k)], -60, 0, c.pk (ks (0, 0)), [], { coin := k }⟩ fun i => .adv (9 + i)).1 [] [0]
  let y ← c.prove ks c.disk0 n.chain p [] [] 0 0 fun i => .adv (99 + i)
  pure (← (c.made p 0).1.head?, y.1, c.mkBlk n.chain [y.1], y.2.1)
variable (lt : c.Wit → Doc Term) (od : Term → Term → Bool) (C : List Role)
def andThen (ms : List (Move c)) (f : World c → Option (List (Move c))) : List (Move c) := ms ++ ((Fast.runQ lt (symEnv accts C od) (World.start c) ms).bind f).getD []
inductive Story | busy | listed | grid | attacked | forged | padded
  deriving DecidableEq
/-- what comes before the payment, the same on both sides -/
def before : Story → List (Move c)
  /- two deposits, merged and lifted unseen, mined; a sibling block -/
  | .busy => deposit 0 0 0 ++ deposit 1 1 0 ++ [.agg 0 0 .merge [0, 1], .mine 0 [], .agg 0 1 (.lift 0) [2], .mine 1 [3], .mine 1 []] ++ credits 2
  /- a service is sent a list for the note x, for epoch 2, with a decoy -/
  | .listed => deposit 0 0 0 ++ [.mine 0 [0]] ++ credits 1 ++ [.ask (0, 0) (.out 0 0) 0 1 ⟨2, 3, 1, 0, false, false, true, 0, 0, none⟩ [.svc 0]]
  /- 15 empty blocks, so that the payment is anchored at block 16 -/
  | .grid => deposit 0 0 0 ++ [.mine 0 [0]] ++ (List.range 15).map (fun i => .mine (i + 1) []) ++ credits 16
  | .padded => .reveal (.pk (3, 0)) :: deposit 0 0 0 ++ [.mine 0 [0]] ++ (List.range 15).map (fun i => .mine (i + 1) []) ++ credits 16
  /- a forged block pays party 0, which is given that note, x; an offer is mined -/
  | .attacked => andThen lt od C (andThen lt od C (deposit 0 0 0 ++ [.mine 0 [0], .reveal (.pk (0, 0))]) fun w =>
      (hostile w 1 2 (pkOf c (symEnv accts C) (0, 0))).map fun y => [.forge 1 y.2.2.1 y.2.2.2, .deliver (0, 0) y.1 2])
      (fun w => (hostile w 2 4 (c.pk (c.pak (.adv 0) 1))).map fun y => [.offer y.2.1 y.2.2.2, .mine 2 [1]]) ++ credits 3 (.got 0)
  /- the same, but the coalition pays only itself -/
  | .forged => andThen lt od C (andThen lt od C (deposit 0 0 0 ++ [.mine 0 [0]]) fun w => (hostile w 1 2 (c.pk (c.pak (.adv 0) 2))).map fun y => [.forge 1 y.2.2.1 y.2.2.2])
      (fun w => (hostile w 2 4 (c.pk (c.pak (.adv 0) 1))).map fun y => [.offer y.2.1 y.2.2.2, .mine 2 [1]]) ++ credits 3
/-- the payment, sent to the mempool if the coalition is there, else mined -/
def payment (z : Story) (left : Bool) : List (Move c) :=
  let (r, v, t, x) : Nat × Nat × Nat × NRef := match z with
    | .busy => (2, 4, 2, .out 0 0) | .listed => (1, 1, 1, .out 0 0) | .grid | .padded => (1, 1, 16, .out 0 0) | .attacked => (1, 2, 3, .got 0) | .forged => (1, 2, 3, .out 0 0)
  pay left r t x (.out 0 1) (z = .padded) ++ [if C.contains .pool then .send v [.pool] else .mine t [v]]
end
/-- payer, notes spent, payees and values of the last request -/
def lastPlan (x : List Ev) : Option (Nat × List (Acct × NRef) × List (Option Acct × Nat × Nat)) := x.reverse.findSome? fun | .plan _ p _ i o .. => some (p, i, o) | _ => none
/-- the last requests differ in payer, notes spent, payees and values -/
def differ (x y : List Ev) : Bool := (lastPlan x).any fun a => (lastPlan y).any fun b => a.1 != b.1 && !a.2.1.isEmpty && !b.2.1.isEmpty && a.2.1.all (!b.2.1.contains ·) &&
  (a.2.2.map (·.1) != b.2.2.map (·.1)) && (a.2.2.map (·.2.1)).all fun v => v == 0 || !(b.2.2.map (·.2.1)).contains v
/-- every step was taken -/
def allTaken (x : List Ev) : Bool := x.all fun
  | .plan _ _ _ _ _ _ _ _ _ _ _ _ _ ok | .join _ _ _ _ ok | .press _ _ ok | .prove _ _ _ _ _ _ _ ok | .agg _ _ _ _ _ ok | .ask _ _ _ _ _ _ ok | .block _ _ _ _ _ _ ok | .credit _ _ _ ok => ok | _ => true
/-- Two runs in the class B, under the order od, with every step taken, one leak and one view up to the last answer. That answer shows a payment, and the payments differ. -/
def Apart (D : Design) (B : List Ev → Bool) (L : Leak) (C : List Role) (od : Term → Term → Bool := Term.lt) (X : List (Doc Term) → List Ev → Bool := fun _ _ => true) : Prop := ∃ p q : Play D accts C,
  p.lt = od ∧ q.lt = od ∧ (∀ mde, p.good mde B = true ∧ q.good mde B = true) ∧ L C p.x = L C q.x ∧ p.seen 1 = q.seen 1 ∧ allTaken p.x = true ∧ allTaken q.x = true ∧
  differ p.x q.x = true ∧ p.w.view.head?.any (7 ≤ ·.words.length) = true ∧ X (p.w.view.map (·.wire p.lt)) q.w.ev = true
def check (c : Core Term) (lt : c.Wit → Doc Term) (z : Story) (B : List Ev → Bool) (L : Leak) (C : List Role) (od : Term → Term → Bool := Term.lt)
    (X : List (Doc Term) → List Ev → Bool := fun _ _ => true) : Bool :=
  let E := symEnv accts C od; let ms (b : Bool) := before lt od C z ++ payment C z b
  (Fast.runQ lt E (World.start c) (ms true)).any fun w => (Fast.runQ lt E (World.start c) (ms false)).any fun v =>
    [w, v].all (fun u => fair .fresh u && fair .any u && !taped u && B u.ev.reverse && allTaken u.ev.reverse) &&
    [true, false].all (fun b => (ms b).all fun | m@(.plan ..) => m.input.words.all fun x => (acctOf c E x).isNone | _ => true) &&
    L C w.ev.reverse == L C v.ev.reverse && (payment (c := c) C z true).map Move.input == (payment (c := c) C z false).map Move.input && w.view.tail == v.view.tail &&
    differ w.ev.reverse v.ev.reverse && w.view.head?.any (7 ≤ ·.words.length) && X (w.view.map (·.wire od)) v.ev
theorem apart_of {D : Design} {od lt z B L C X} (tot : StrictTotal od) (l : ∀ x, ((D Term (symOps od)).docWit x).words ⊆ (lt x).words)
    (h : check (D Term (symOps od)) lt z B L C od X = true) : Apart D B L C od X := by
  simp only [check, Fast.runQ_eq _ _ l] at h
  obtain ⟨w, a, h⟩ := (Option.any_eq_true ..).1 h; obtain ⟨v, b, h⟩ := (Option.any_eq_true ..).1 h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨x, y⟩, n, n'⟩, e⟩, i⟩, t⟩, d⟩, k⟩, u⟩ := h
  refine ⟨⟨_, tot, _, w, a⟩, ⟨_, tot, _, v, b⟩, rfl, rfl, fun mde => ⟨?_, ?_⟩, e, ?_, x.2, y.2, d, k, u⟩
  · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by cases mde; exact x.1.1.1.1; exact x.1.1.1.2, x.1.1.2⟩, Bool.and_eq_true_iff.2 ⟨rfl, List.all_eq_true.2 fun m q => by have := List.all_eq_true.1 n m q; cases m <;> exact this⟩⟩, x.1.2⟩
  · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by cases mde; exact y.1.1.1.1; exact y.1.1.1.2, y.1.1.2⟩, Bool.and_eq_true_iff.2 ⟨rfl, List.all_eq_true.2 fun m q => by have := List.all_eq_true.1 n' m q; cases m <;> exact this⟩⟩, y.1.2⟩
  · simp only [Play.seen, List.drop_one, List.map_append, i, t]
/-- two runs in B with one leak, alike in all that is seen, whose last payments differ -/
def Alike (D : Design) (B : List Ev → Bool) (L : Leak) (C : List Role) : Prop := ∃ p q r : Play D accts C, p.good .fresh B = true ∧ r.good .fresh B = true ∧ differ p.x q.x = true ∧
  r.act = q.act ∧ LeakEq (L C p.x) (L C r.x) ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0) ∧ p.w.view.head?.any (7 ≤ ·.words.length) = true
theorem Apart.alikeO {D B L C od X ok} (h : Apart D B L C od X) (e : ok od) (k : PassiveSlot.PrivAtO D ok .fresh B L accts C) : Alike D B L C := by
  obtain ⟨p, q, lp, lq, gd, l, v, -, -, d, n, -⟩ := h
  obtain ⟨r, -, a, b, e', o⟩ := (k p q (lp ▸ e) (lq ▸ e) (gd _).1 (gd _).2 (l ▸ Obs.Iso.refl _)).1 (v ▸ (lp.trans lq.symm) ▸ oeq_refl)
  exact ⟨p, q, r, (gd _).1, b, d, a, e', o, n⟩
theorem Apart.alike {D B L C od X} (h : Apart D B L C od X) (k : PrivAt D .fresh B L accts C) : Alike D B L C := by
  obtain ⟨p, q, lp, lq, gd, l, v, -, -, d, n, -⟩ := h
  obtain ⟨r, a, b, e', o⟩ := (k p q (gd _).1 (gd _).2 (l ▸ Obs.Iso.refl _)).1 (v ▸ (lp.trans lq.symm) ▸ oeq_refl)
  exact ⟨p, q, r, (gd _).1, b, d, a, e', o, n⟩
abbrev s : Sw := ⟨false, false, true, true⟩
abbrev g := dialOf s.par s.two s.rows
abbrev H := hGap s.par s.two s.rows
abbrev o := symOps
theorem law : Nonempty (Law o s.par H) := ⟨hGap_law o false s.ok.ok _ (Safe.ord_of TakenNotions.ord) (numInj_sym _) nofun⟩
section
variable (t : Fast.Srt Term) (r : Fact Term → Wit Term → Option (List (Term × Term)))
abbrev cV : Core Term := Fast.coreF o s.par true H t r
abbrev cN : Core Term := Fast.profF o t (cV t r)
abbrev cS : Core Term := let c := nodeS s.par H true Term o; { cV t r with Ask := Lst Term, docAsk := fun q => .list [dl (fun j : Nat => .n j) ((q.reads.map (·.1 / 3)).mergeSort), .n q.2, .n q.3, .bag ((t _ dTags q.lists).map dTags)], want := c.want, ask := c.ask, serve := c.serve }
end
abbrev srt := Fast.srt o
abbrev rel := Fast.Rs o s.par H
abbrev atTarget (C : List Role) (x : List Ev) := inPool g x && decl g s.decl x && (noAsk g C x && relFn g C s.decl x x && Priv.TallyMatch.closes 16 C s.decl x)
/-- the newest answer on the left shows a number that is not the total on the right -/
def tells (C : List Role) (v : List (Doc Term)) (x : List Ev) : Bool := (Shows.total C (x.map Ev.req)).any fun n : Nat => (Shows.newest (Doc.list v).skel).any (· != (n : Int))
/-- from the form that the kernel evaluates -/
theorem onV {z B L C X} (h : check (cV srt rel) Fast.light z B L C Term.lt X = true) : Apart (V s) B L C Term.lt X := by
  obtain ⟨l⟩ := law; rw [srt, rel, Fast.srt_eq, Fast.Rs_eq o s.par H l] at h; exact apart_of (D := V s) TakenNotions.ord Fast.light_ok h
theorem onN {z B L C X} (h : check (cN srt rel) Fast.light z B L C Term.lt X = true) : Apart (N s) B L C Term.lt X := by
  obtain ⟨l⟩ := law; rw [srt, rel, Fast.srt_eq, Fast.Rs_eq o s.par H l] at h; exact apart_of (D := N s) TakenNotions.ord Fast.light_ok h
theorem onS {z B L C X} (h : check (cS srt rel) Fast.light z B L C Term.lt X = true) : Apart (nodeS s.par H true) B L C Term.lt X := by
  obtain ⟨l⟩ := law; rw [srt, rel, Fast.srt_eq, Fast.Rs_eq o s.par H l] at h; exact apart_of (D := nodeS s.par H true) TakenNotions.ord Fast.light_ok h
theorem broken {z B L C} (h : check (Shows.shows (cV srt rel)) Fast.light z B L C Term.lt (tells C) = true) (mde) :
    ¬ Shows.ClauseA (Shows.Shows (V s)) mde B L accts C ∧ ¬ CountAt (Shows.Shows (V s)) mde B L accts C := by
  obtain ⟨l⟩ := law; rw [srt, rel, Fast.srt_eq, Fast.Rs_eq o s.par H l] at h
  obtain ⟨p, q, lp, lq, gd, e, v, -, -, -, -, x⟩ := apart_of (D := Shows.Shows (V s)) TakenNotions.ord Fast.light_ok h
  obtain ⟨n, t, x⟩ := (Option.any_eq_true ..).1 x; obtain ⟨k, u, x⟩ := (Option.any_eq_true ..).1 x
  exact Shows.lost p q (lp.trans lq.symm) (gd mde).1 (gd mde).2 e v t u (bne_iff_ne.1 x)
/-- closes check … = true by evaluation, comparing the two leaks node by node -/
scoped macro "play_check" : tactic => `(tactic| (simp only [check, Doc.beq_sameBy]; decide +kernel))
theorem honestV : Apart (V s) (cut (inPool g)) (leakK g) [.pool] := onV (z := .busy) (by play_check)
theorem honestN : Apart (N s) (dim [] (inPool g)) (leakK g) [] := onN (z := .busy) (by play_check)
theorem servedS : Apart (nodeS s.par H true) (cut fun x => true && inPool g x && Lists.listed g [.svc 0] x) (Lists.leakL g (UnseenMerges.ListView.epo s.par s.two s.rows)) [.svc 0] := onS (z := .listed) (by play_check)
theorem targetV : Apart (V s) (cut (atTarget [])) (leakBaseD s.decl) [] := onV (z := .grid) (by play_check)
theorem targetN : Apart (N s) (dim [] (atTarget [])) (leakBaseD s.decl) [] := onN (z := .grid) (by play_check)
theorem blockV : Apart (V s) (cut (inBlock g s.decl [.pool])) (leakBaseAnd .ancBlock s.decl) [.pool] := onV (z := .busy) (by play_check)
theorem lindV : Apart (V s) (fun x => (true && lone x && okAll x) && inLInd x) (shape) [] := onV (z := .attacked) (by play_check)
theorem lindN : Apart (N s) (cut fun x => wide allowAll x && (noAgg x && lone x)) (shape) [] := onN (z := .attacked) (by play_check)
theorem wideV : Apart (V s) (cut fun x => true && wide allowAll x && rigid [.pool] x.reverse) (shapeM) [.pool] := onV (z := .attacked) (by play_check)
theorem wideN : Apart (N s) (cut fun x => true && wide allowAll x && sentTo [.pool] x.reverse) (shapeM) [.pool] := onN (z := .attacked) (by play_check)
theorem activeV : Apart (V s) (cut (pinned (inFree g) accts [.pool])) (leakK g) [.pool] := onV (z := .attacked) (by play_check)
theorem ledV : Apart (V s) (cut (pinned (inLed g) accts [.pool])) (leakK g) [.pool] := onV (z := .attacked) (by play_check)
theorem partsN : Apart (N s) (cut fun x => true && inPool g x) (Pool.parts g (Pool.tl g [.pool]) (leakK g)) [.pool] := onN (z := .busy) (by play_check)
/-! With history in epoch trees, under an order with a least and a greatest word. -/
open Law.StandardPayment.Trees (le le_ok)
abbrev gT := dialOf s.par s.two 16384
abbrev T : Design := QuadSorting.designQuadV s.par s.two 13 8 16384 true
theorem onT {z B L C} (h : check (Fast.coreF (symOps le) s.par true (hQuad s.par false false 13 8 16384) (Fast.srt (symOps le)) (Fast.Rs (symOps le) s.par (hQuad s.par false false 13 8 16384)))
    Fast.light z B L C le = true) : Apart T B L C le := by
  rw [Fast.srt_eq, Fast.Rs_eq _ _ _ (hQuad_law (two := false) (symOps le) s.ok.ok nofun 13 8 16384 (Safe.ord_of le_ok.1) (numInj_sym _) (split_plain _ _) (by decide) (by decide))] at h
  exact apart_of (D := T) le_ok.1 Fast.light_ok h
theorem honestT : Apart T (cut (inPool gT)) (leakK gT) [.pool] le := onT (z := .busy) (by play_check)
theorem wideT : Apart T (cut fun x => true && wide allowAll x && rigid [.pool] x.reverse) shapeM [.pool] le := onT (z := .attacked) (by play_check)
theorem activeT : Apart T (cut (inActive gT accts [.pool])) (leakK gT) [.pool] le := onT (z := .forged) (by play_check)
/-- So each privacy theorem hides who paid whom, how much and from which note, in these runs. -/
theorem alike : Alike (V s) (cut (inPool g)) (leakK g) [.pool] ∧
    Alike (N s) (dim [] (inPool g)) (leakK g) [] ∧
    Alike (nodeS s.par H true) (cut fun x => true && inPool g x && Lists.listed g [.svc 0] x) (Lists.leakL g (UnseenMerges.ListView.epo s.par s.two s.rows)) [.svc 0] ∧
    Alike (V s) (cut (atTarget [])) (leakBaseD s.decl) [] ∧
    Alike (N s) (dim [] (atTarget [])) (leakBaseD s.decl) [] ∧
    Alike (V s) (cut (inBlock g s.decl [.pool])) (leakBaseAnd .ancBlock s.decl) [.pool] ∧
    Alike (V s) (fun x => (true && lone x && okAll x) && inLInd x) (shape) [] ∧
    Alike (N s) (cut fun x => wide allowAll x && (noAgg x && lone x)) (shape) [] ∧
    Alike (V s) (cut fun x => true && wide allowAll x && rigid [.pool] x.reverse) (shapeM) [.pool] ∧
    Alike (N s) (cut fun x => true && wide allowAll x && sentTo [.pool] x.reverse) (shapeM) [.pool] ∧
    Alike (V s) (cut (pinned (inFree g) accts [.pool])) (leakK g) [.pool] ∧
    Alike (V s) (cut (pinned (inLed g) accts [.pool])) (leakK g) [.pool] ∧
    Alike (N s) (cut fun x => true && inPool g x) (Pool.parts g (Pool.tl g [.pool]) (leakK g)) [.pool] ∧
    Alike T (cut (inPool gT)) (leakK gT) [.pool] ∧ Alike T (cut fun x => true && wide allowAll x && rigid [.pool] x.reverse) shapeM [.pool] ∧ Alike T (cut (inActive gT accts [.pool])) (leakK gT) [.pool] :=
  have b := built s .fresh accts [.pool] fun _ => true
  ⟨honestV.alike (honest s _ _ _).1.1.1,
    honestN.alike (honest s _ _ _).2.1.1.1,
    servedS.alike (served s _ _ _).1.1,
    targetV.alike (at_target s _ _ _ rfl).1.1.1.1,
    targetN.alike (at_target s _ _ _ rfl).1.2.1.1,
    blockV.alike (block_ s _ _ _ rfl).1.1.1,
    lindV.alike ((four s accts [] rfl fun _ => true).1.1 _ _),
    lindN.alike ((four s accts [] rfl fun _ => true).2.1 _ _),
    wideV.alike (four s _ _ rfl fun _ => true).2.2.1.1,
    wideN.alike (four s _ _ rfl fun _ => true).2.2.2.1,
    activeV.alike (active s _ _ _ _ (.inl rfl)).1.1,
    ledV.alike (active s _ _ _ _ (.inr rfl)).1.1,
    partsN.alike ((honest s _ _ _).2.2 _ fun _ _ => .rfl).1.1,
    honestT.alikeO le_ok.2 b.2.2.1.2.1.1.1, wideT.alikeO le_ok.2 (b.2.2.2.2.2 rfl).1.2.1.1, activeT.alikeO le_ok.2 b.2.2.2.2.1.2.1.1⟩
/-- The core that shows totals fails (A) and (C) in each of the four cases. -/
theorem shown_lost (mde) : let Z B L C := ¬ Shows.ClauseA (Shows.Shows (V s)) mde B L accts C ∧ ¬ CountAt (Shows.Shows (V s)) mde B L accts C
    Z (cut (inPool g)) (leakK g) [.pool] ∧
    Z (cut (atTarget [])) (leakBaseD s.decl) [] ∧
    Z (fun x => (true && lone x && okAll x) && inLInd x) (shape) [] ∧
    Z (cut (pinned (inFree g) accts [.pool])) (leakK g) [.pool] :=
  ⟨broken (z := .busy) (by play_check) mde, broken (z := .grid) (by play_check) mde, broken (z := .attacked) (by play_check) mde, broken (z := .attacked) (by play_check) mde⟩
end LedgerRules.SettingsPrivacy.Pairs
#print axioms LedgerRules.SettingsPrivacy.Pairs.alike
#print axioms LedgerRules.SettingsPrivacy.Pairs.shown_lost
