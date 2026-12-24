import NistP.Kernel.All
import Isa.A64.AbiCheck
/-! # Entries and calls with buffers of thousands of words: no list of cells is searched once for each cell -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Isa Isa.Sym Isa.Core Isa.X86

def cellsBy (t : Places) (g : Sig) (nD : Nat) (out : Bool) : List (List Val × Nat) :=
  (g.args.zipIdx.filter (·.1.out == out)).map fun a =>
    ((List.range ((a.1.size + 7) / 8)).map fun k => (t.get (.cell (nD + 1 + a.2) k)).getD .any, a.1.size)

def cellsT (g : Sig) (nD : Nat) (out : Bool) (l : List (Place × Val)) : List (List Val × Nat) := cellsBy (placeTable l) g nD out

theorem cellsT_eq : cellsT = Sig.cells := by
  funext g nD out l; simp only [cellsT, cellsBy, Sig.cells, get_placeTable]

def wireB (g : Sig) (nD : Nat) (c1 c2 : Contract) (i : Nat) : Val :=
  match c2.inTable.get i with
  | none => .any
  | some P =>
    if P.own nD || (!g.alias && ((placeTable c1.pre).get P).isSome) then
      match (placeTable c1.post).get P with
      | some v => v
      | none => ((placeTable c1.pre).get P).getD .any
    else .any

theorem lookup_isSome (P : Place) : ∀ l : List (Place × Val), (l.lookup P).isSome = l.any (·.1 == P)
  | [] => rfl
  | (Q, v) :: r => by
    rw [List.lookup_cons, List.any_cons, ← lookup_isSome P r]
    by_cases h : P = Q
    · simp [h]
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

theorem wireB_eq : wireB = wire := by
  funext g nD c1 c2 i; simp only [wireB, wire, get_placeTable, Contract.get_inTable, lookup_isSome]; rfl

open Elab in
/-- As `by_tables%`, also for cells and wires. -/
elab "by_all_tables% " n:ident : term => do
  let d ← getConstInfoDefn (← realizeGlobalConstNoOverload n)
  return d.value.replace fun
    | .const c _ => ([(``Contract.after, ``afterT), (``Contract.known, ``knownT), (``inpsDistinct, ``distinctT), (``Sig.cells, ``cellsT), (``wire, ``wireB)].lookup c).map mkConst
    | _ => none

def abiB : Sig → Nat → Nat → Nat → Contract → Contract → Bool := by_all_tables% abiCheck
def publicB : Sig → Nat → Nat → Nat → Contract → Contract → Bool := by_all_tables% abiCheckP
def armB : Sig → Nat → Nat → Nat → Contract → Contract → Bool := by_all_tables% A64.abiCheck
def wiringB : Sig → Nat → Contract → Contract → Nat → Wiring := by_all_tables% wiring
def armWiringB : Sig → Nat → Contract → Contract → Nat → Wiring := by_all_tables% A64.wiring

theorem abiB_eq : abiB = abiCheck := by unfold abiB; rw [afterT_eq, knownT_eq, distinctT_eq, cellsT_eq]; rfl
theorem publicB_eq : publicB = abiCheckP := by unfold publicB; rw [afterT_eq, knownT_eq, distinctT_eq, cellsT_eq]; rfl
theorem armB_eq : armB = A64.abiCheck := by unfold armB; rw [afterT_eq, knownT_eq, distinctT_eq, cellsT_eq]; rfl
theorem wiringB_eq : wiringB = wiring := by unfold wiringB; rw [cellsT_eq, wireB_eq]; rfl
theorem armWiringB_eq : armWiringB = A64.wiring := by unfold armWiringB; rw [cellsT_eq, wireB_eq]; rfl

def abiAt (p : Program) (e : Entry) (r : Nat) (c1 c2 : Contract) : Bool := abiB e.sig p.data.length e.m r c1 c2
def wiredAt (p : Program) (e : Entry) (f2 : Fn) (w : Wiring) (c1 c2 : Contract) : Bool := decide (wiringB e.sig p.data.length c1 c2 f2.nIn = w)

set_option maxRecDepth 100000
kernelize cellsT
kernelize wireB
kernelize abiB
kernelize wiringB
kernelize abiAt
kernelize wiredAt
kernelize publicB
kernelize armB
kernelize armWiringB

noncomputable def _root_.Isa.Sig.cells.k2 := cellsT.k
theorem _root_.Isa.Sig.cells.k2_eq : Sig.cells.k2 = Sig.cells := cellsT.k_eq.trans cellsT_eq
noncomputable def _root_.Isa.wire.k2 := wireB.k
theorem _root_.Isa.wire.k2_eq : wire.k2 = wire := wireB.k_eq.trans wireB_eq
noncomputable def _root_.Isa.abiCheckP.k2 := publicB.k
theorem _root_.Isa.abiCheckP.k2_eq : abiCheckP.k2 = abiCheckP := publicB.k_eq.trans publicB_eq
noncomputable def _root_.Isa.A64.abiCheck.k2 := armB.k
theorem _root_.Isa.A64.abiCheck.k2_eq : A64.abiCheck.k2 = A64.abiCheck := armB.k_eq.trans armB_eq
noncomputable def _root_.Isa.A64.wiring.k2 := armWiringB.k
theorem _root_.Isa.A64.wiring.k2_eq : A64.wiring.k2 = A64.wiring := armWiringB.k_eq.trans armWiringB_eq

theorem checkAt_big {p : Program} {e : Entry} {f1 f2 w r c1 c2}
    (h1 : Sym.check p (e.jobs p.data.length r).1 = some (c1, f1)) (h2 : Sym.check p (e.jobs p.data.length r).2 = some (c2, f2))
    (a : abiAt.k p e r c1 c2 = true) (b : wiredAt.k p e f2 w c1 c2 = true) : e.checkAt p f1 f2 w r = true := by
  rw [abiAt.k_eq, abiAt, abiB_eq] at a
  rw [wiredAt.k_eq, wiredAt, wiringB_eq] at b
  exact Entry.checkAt_of h1 h2 (by rw [Entry.rest.k_eq, Entry.rest, a, b]; rfl)

/-! A call by contract asks, for each word of the stack that it leaves, whether the contract's premise names it. -/

def buckets : List (Place × Val) → Trie (List (Place × Val))
  | [] => .nil
  | e :: r => (buckets r).set e.1.key (e :: ((buckets r).get e.1.key).getD [])

theorem contains_buckets (e : Place × Val) : ∀ pre, (((buckets pre).get e.1.key).getD []).contains e = pre.contains e
  | [] => by simp [buckets]
  | x :: r => by
    rw [buckets, Trie.get_set, List.contains_cons, ← contains_buckets e r]
    split
    · rename_i h; rw [Option.getD_some, List.contains_cons, h]
    · rename_i h; rw [beq_false_of_ne (fun q => h (by rw [q])), Bool.false_or]

def markBy (nData : Nat) (μ : BaseMap) (b : Nat) (t : Trie (List (Place × Val))) : List (Place × Val) → Guard → Guard
  | [], G => G
  | e :: r, G =>
    match onStack nData μ b e.1 with
    | some o => markBy nData μ b t r (if !Nat.beq ((G.stale >>> o) % 256) 0 && ((t.get e.1.key).getD []).contains e then G else G.mark o 8)
    | none => markBy nData μ b t r G

def markT (nData : Nat) (μ : BaseMap) (b : Nat) (pre post : List (Place × Val)) (G : Guard) : Guard := markBy nData μ b (buckets pre) post G

theorem markT_eq : markT = markPost := by
  funext nData μ b pre post
  induction post with
  | nil => rfl
  | cons e r ih => funext G; simp only [markT, markBy, markPost, contains_buckets, ← ih]; rfl

kernelize markT
close_matches markT.k
noncomputable def markFew := markT.k.c
theorem markFew_k : markFew = markPost.k := markT.k.c_eq.trans (markT.k_eq.trans (markT_eq.trans markPost.k_eq.symm))
theorem markFew_eq : markFew = markPost.k.c := markFew_k.trans markPost.k.c_eq.symm

/-- A copy of `c` with the given constants in the places of others at any depth, and the proof that it is `c`. -/
partial def swapped (given : List (Name × Name × Name)) (c : Name) : StateRefT (NameMap (Option (Name × Name))) MetaM (Option (Name × Name)) := do
  if let some r := given.lookup c then return some r
  if let some r := (← get).find? c then return r
  modify (·.insert c none)
  let some (.defnInfo d) := (← getEnv).find? c | return none
  let below ← d.value.getUsedConstants.filterMapM fun x => return (← swapped given x).map (x, ·)
  if below.isEmpty then return none
  let cs := below.map (mkConst ·.1)
  let t ← Isa.Kernelize.abstractConsts d.value cs
  let mut τ ← Isa.Kernelize.arrows cs.toList d.type
  let mut (prf, l, r) := (← mkEqRefl t, t, t)
  for (g, k, h) in below do
    let (α, β) := (τ.bindingDomain!, τ.bindingBody!)
    prf := mkApp8 (.const ``congr [← getLevel α, ← getLevel β]) α β l r (mkConst k) (mkConst g) prf (mkConst h)
    (l, r, τ) := (mkApp l (mkConst k), mkApp r (mkConst g), β)
  let (n, e) := (c ++ `few, c ++ `few_eq)
  addDecl <| .defnDecl { d with name := n, value := l.headBeta, all := [n] }
  modifyEnv (addNoncomputable · n)
  addDecl <| .thmDecl { name := e, levelParams := [], type := ← mkEq (mkConst n) (mkConst c), value := prf }
  modify (·.insert c (some (n, e)))
  return some (n, e)

run_meta discard <| ([``runTM.k.c, ``relStep.k].forM fun c =>
  discard <| swapped [(``markPost.k.c, ``markFew, ``markFew_eq), (``markPost.k, ``markFew, ``markFew_k)] c).run {}

noncomputable def _root_.Isa.Sym.markPost.k2 := markFew
theorem _root_.Isa.Sym.markPost.k2_eq : markPost.k2 = markPost := markFew_k.trans markPost.k_eq
noncomputable def _root_.Isa.Sym.guardUse.k2 := guardUse.k.few
theorem _root_.Isa.Sym.guardUse.k2_eq : guardUse.k2 = guardUse := guardUse.k.few_eq.trans guardUse.k_eq
noncomputable def relStep.k2 := relStep.k.few
theorem relStep.k2_eq : relStep.k2 = relStep := relStep.k.few_eq.trans relStep.k_eq

theorem stepFew {code ms data p j n m r r'} (hm : ms = Trie.meanings code) (H : Sym.Reach code data p j n r)
    (e : runTM.k.c.few code ms p j m r H.ok = some r') : Sym.Reach code data p j (n + m) r' :=
  H.stepC hm (runTM.k.c.few_eq ▸ e)

/-- `proveRun` with this executor. -/
unsafe def bigRun (pn : Name) (ctx : Array Lean.Expr) (J : Job) (n : Nat) (re H : Lean.Expr) (r : Raw) (stop : Nat) (last : Option Lean.Expr) :
    M (Lean.Expr × Lean.Expr) := do
  let (pv, code) ← programOf pn
  let g : Cfg := { J.cfg pv with code }
  let mut (r, re, H, n, ratio) := (r, re, H, n, 400)
  while n < stop do
    let some (k, cost, r') ← stepsUpTo g (stop - n) (8000000 / ratio) r | throwError "a step after {n} fails"
    let re' ← match last.filter fun _ => n + k == stop with | some x => pure x | none => rawState r'
    let piece := addThm (reachE ctx (n + k) re') (mkAppN (mkConst ``stepFew) #[ctx[0]!, mkConst (pn ++ `sems), ctx[1]!, ctx[2]!, ctx[3]!,
      mkRawNatLit n, mkRawNatLit k, re, re', mkConst (pn ++ `sems_eq), H, reflRaw re'])
    let some t ← if k ≤ 1 then some <$> piece else bounded piece | ratio := max (4 * ratio) (16000000 / cost); continue
    H := t; r := r'; re := re'; n := n + k
    ratio := max (ratio / 4) ((← kernelCost.swap 0) / cost) + 1
  return (re, H)

def callsBig (J : Job) : Bool := J.uses.any (·.c.pre.length > 1000)

/-- `proveCheck`, for a run that is not left to other processes. -/
unsafe def bigCheck (p job c fn : Lean.Expr) : M Lean.Expr := do
  let some pn := p.constName? | throwError "the program is not a constant"
  let J ← jobOf job
  if (← planning.get).isSome || !callsBig J then return ← proveCheck p job c fn
  programTables pn
  let some r0 := startT (unsafeCast (← constValue (pn ++ `mem))) (← programOf pn).1 J | throwError "the job does not start"
  let ctx := #[mkConst (pn ++ `trie), mkConst (pn ++ `mem), p, job]
  let re ← rawState r0
  let H ← addThm (reachE ctx 0 re) (mkAppN (mkConst ``Sym.Reach.startK) (ctx ++ #[re, reflRaw re]))
  let (last, H) ← bigRun pn ctx J 0 re H r0 J.steps none
  proveEnd pn ctx J.steps last H c fn

unsafe def bigWhole : Handler := fun prove g e => do
  let #[p, j] := e.getAppArgs | return false
  if let some (_, _, .app _ x) := (← instantiateMVars (← g.getType)).eq? then
    if let (``Prod.mk, #[_, _, c, fn]) := x.getAppFnArgs then
      if p.isConst && j.isConst && c.isConst && fn.isConst then g.assign (← bigCheck p j c fn); return true
  runHandler prove g e

unsafe def bigSegment : Handler := fun _ g e => do
  let #[p, j, c, fn] := e.getAppArgs | return false
  unless p.isConst && j.isConst && c.isConst && fn.isConst do return false
  g.assign (mkApp5 (mkConst ``checkEq_of) p j c fn (← bigCheck p j c fn))
  return true

unsafe def bigStretch (g : MVarId) (t : Lean.Expr) : M Bool := do
  let (``Isa.Kernel.After, #[a, H, b]) := t.getAppFnArgs | return false
  let (``Sym.Reach, #[tr, mem, .const pn [], job, .lit (.natVal n), re]) := a.getAppFnArgs | return false
  let (``Sym.Reach, #[_, _, _, _, .lit (.natVal stop), last]) := b.getAppFnArgs | return false
  let J ← jobOf job
  unless callsBig J do return false
  discard <| constValue (pn ++ `mem)
  g.assign (← bigRun pn #[tr, mem, mkConst pn, job] J n re H (unsafeCast (← constValue re.constName!)) stop (some last)).2
  return true

/-- `proveResidue` with the tables above. -/
unsafe def bigResidue (ctx : Array Lean.Expr) (pv : Program) (ev : Entry) (r : Nat) : M Lean.Expr := do
  let #[p, en, f1, f2, w] := ctx | throwError "not an entry"
  let jobT := mkConst ``Job
  let jobs := mkApp3 (mkConst ``Entry.jobs) en (← mkAppM ``List.length #[mkApp (mkConst ``Program.data) p]) (natE r)
  let (j1, j2) := ev.jobs pv.data.length r
  let half (proj : Name) (J : Job) (f : Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
    let some (c, _) := Sym.check pv J | throwError "residue {r} is refused"
    let cE ← addValue (← freshName "contract") (mkConst ``Contract) (← quoteValue (mkConst ``Contract) (unsafeCast c)).1 (unsafeCast c)
    let jE ← addValue (← freshName "job") jobT (← quoteValue jobT (unsafeCast J)).1 (unsafeCast J)
    let job := mkApp3 (mkConst proj [0, 0]) jobT jobT jobs
    let t ← bigCheck p jE cE f
    return (cE, mkApp9 (mkConst ``check_same) p job jE cE cE f (← sameByRfl job jE) (← mkEqRefl cE) t)
  let (c1, h1) ← half ``Prod.fst j1 f1
  let (c2, h2) ← half ``Prod.snd j2 f2
  let tt := mkConst ``Bool.true
  let holds (e : Lean.Expr) : M Lean.Expr := do addThm (← mkEq e tt) (← mkEqRefl tt)
  let a ← holds (mkAppN (mkConst ``abiAt.k) #[p, en, natE r, c1, c2])
  let b ← holds (mkAppN (mkConst ``wiredAt.k) #[p, en, f2, w, c1, c2])
  addThm (← mkEq (mkAppN (mkConst ``Entry.checkAt) (ctx.push (natE r))) tt) (mkAppN (mkConst ``checkAt_big) (ctx ++ #[natE r, c1, c2, h1, h2, a, b]))

def isBig (e : Entry) : Bool := e.sig.args.any (·.size > 4096)

unsafe def bigEntry : Handler := fun prove g e => do
  let ctx := e.getAppArgs
  let #[p, en, _, _, _] := ctx | return false
  let some (pv, ev) ← entryOf p en | return false
  unless isBig ev do return ← entryHandler prove g e
  let tt ← mkEqRefl (mkConst ``Bool.true)
  let mut acc := tt
  for i in [0:ev.m / 16] do
    acc := mkAppN (mkConst ``Entry.checkFrom_succ) (ctx ++ #[natE i, ← bigResidue ctx pv ev (16 * i + 8), acc])
  g.assign (← addThm (← mkEq (mkAppN (mkConst ``Entry.check) ctx) (mkConst ``Bool.true))
    (mkAppN (mkConst ``Entry.check_of) (ctx ++ #[natE (ev.m / 16), tt, acc])))
  return true

/-- The comparisons with a calling convention are short on tables, however long compiled code takes for them. -/
unsafe def onTables (f eq : Name) : Handler := fun _ g e => do
  let args := e.getAppArgs
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  if args.size < 5 then return false
  for a in args do
    unless ← isValue a do if (← costOf (← inferType a) a).2 > 2000 then return false
  let s : Sig := unsafeCast (← evalObj (mkConst ``Sig) args[0]!)
  unless s.args.any (·.size > 4096) do return false
  let h ← mkFreshExprMVar (← mkEq (mkAppN (mkConst f) args) v)
  kernelRfl h.mvarId! (← costOf ty e).1
  let same ← args.foldlM (fun h a => do mkCongrFun h a) (mkConst eq)
  g.assign (← mkEqTrans (← mkEqSymm same) (← instantiateMVars h))
  return true

unsafe def allAtOnce : Handler := fun _ g e => do
  let some (ty, _, _) := (← instantiateMVars (← g.getType)).eq? | return false
  for a in e.getAppArgs do
    unless ← isValue a do if (← costOf (← inferType a) a).2 > 2000 then return false
  kernelRfl g (← costOf ty e).1
  return true

initialize
  handlers.modify (·.insert ``markPost (unsafe allAtOnce))
  for (c, f, eq) in [(``abiCheck, ``abiB, ``abiB_eq), (``abiCheckP, ``publicB, ``publicB_eq), (``wiring, ``wiringB, ``wiringB_eq),
      (``A64.abiCheck, ``armB, ``armB_eq), (``A64.wiring, ``armWiringB, ``armWiringB_eq)] do
    handlers.modify (·.insert c (unsafe onTables f eq))
  handlers.modify fun m => ((m.insert ``Entry.check (unsafe bigEntry)).insert ``Sym.check (unsafe bigWhole)).insert ``checkEq (unsafe bigSegment)
  statements.modify (#[unsafe bigStretch] ++ ·)

end NistP.Kernel
