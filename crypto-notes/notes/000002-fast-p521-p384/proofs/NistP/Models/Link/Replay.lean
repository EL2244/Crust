import NistP.Models.Link.Defs
/-!
# The checker without its search

`Job.accepts` and `Spec.check` look for the rules that apply and for the values of their variables.  Here these are
given, as lists of commands, so that Lean's kernel can follow a whole scalar multiplication.  Between two lists, facts
are put aside until they are needed; they can be written in elements that later steps read, after which the equations
of the steps before are not needed any more.  The commands are not trusted;
`Record.lean` finds them, and `ReplaySound.lean` has the proof.  This file needs no library beyond Lean's core.
-/
namespace NistP.Link
open Isa.Sym NistP.FPoly
open NistP.Sched

/-- How a program is followed: with lists of factors or without (`lean`), and with the notes that only the search reads. -/
structure Mode where
  lean : Bool
  notes : Bool

def Alg.noteM (m : Nat) (o : Mode) (s : Alg) (r x y : Terms) : Alg :=
  bif o.notes then s.note m r x y else s.addProd m r x y

def Alg.sampled (m : Nat) (o : Mode) (s : Alg) (x : Nat) (q : Terms) : Trie Nat :=
  bif o.notes then s.smp.set x (s.sample m q) else s.smp

/-- A new name for `q`, which is `x y`. -/
def Alg.ghost (m : Nat) (o : Mode) (s : Alg) (q x y : Terms) : Option (Alg × Terms) :=
  bif !Nat.beq (s.N % K) 0 && ok s.N q then
    some ((Alg.addRel m { s with N := s.N + 1, defs := s.defs.set s.N q, smp := s.sampled m o s.N q }
      (sub m q [([s.N], 1)])).noteM m o [([s.N], 1)] x y, [([s.N], 1)])
  else none

/-- `Alg.mulCut` in the given mode. -/
def Alg.mulM (m : Nat) (o : Mode) (s : Alg) (x y : Terms) : Option (Alg × Terms) :=
  bif isConst x || isConst y then some (s, mul m x y) else
  let q := s.reduce m (mul m x y)
  bif o.lean then (bif linear q then some (s.noteM m o q x y, q) else s.ghost m o q x y) else
  let c := (s.facOf m x).1 * (s.facOf m y).1 % m
  let l := merge (s.facOf m x).2 (s.facOf m y).2
  match s.prodOf l with
  | some r => some ((s.addRel m (sub m q (mulTerm m [] c r))).noteM m o (mulTerm m [] c r) x y, s.reduce m (mulTerm m [] c r))
  | none =>
    bif linear q then some ((s.noteM m o q x y).addFac m q c l, q) else
    (s.ghost m o q x y).map fun g => (g.1.addFac m g.2 c l, g.2)

def Alg.evalM (m : Nat) (o : Mode) (env : List Terms) : Expr → Alg → Option (Alg × Terms)
  | .var i, s => some (s, env.getD i [])
  | .const c, s => some (s, const m c)
  | .add a b, s => (evalM m o env a s).bind fun x => (evalM m o env b x.1).bind fun y => some (y.1, add m x.2 y.2)
  | .sub a b, s => (evalM m o env a s).bind fun x => (evalM m o env b x.1).bind fun y => some (y.1, sub m x.2 y.2)
  | .neg a, s => (evalM m o env a s).bind fun x => some (x.1, neg m x.2)
  | .smul c a, s => (evalM m o env a s).bind fun x => some (x.1, mul m (const m c) x.2)
  | .mul a b, s => (evalM m o env a s).bind fun x => (evalM m o env b x.1).bind fun y => y.1.mulM m o x.2 y.2
  | .sq a, s => (evalM m o env a s).bind fun x => x.1.mulM m o x.2 x.2

def Alg.linesM (m : Nat) (o : Mode) : List Expr → List Terms → Alg → Option (Alg × List Terms)
  | [], env, s => some (s, env)
  | e :: es, env, s => (evalM m o env e s).bind fun x => linesM m o es (env ++ [x.2]) x.1

def Alg.defineM (m : Nat) (o : Mode) : List Terms → Nat → Alg → Alg
  | [], _, s => s
  | q :: r, b, s =>
    defineM m o r (b + 1)
      (Alg.addRel m { s with defs := s.defs.set (K * b) q, smp := s.sampled m o (K * b) q } (sub m q [([K * b], 1)]))

/-- `Alg.same` without sample values. -/
def Alg.equal (m : Nat) (s : Alg) (p q : Terms) : Bool :=
  termsEq p q || (s.reduce m (sub m p q)).isEmpty || facEq (s.facOf m p) (s.facOf m q) ||
    zeroX m s.defs 48 (s.reduce m (sub m p q))

def Alg.equals (m : Nat) (s : Alg) : List Terms → List Terms → Bool
  | [], [] => true
  | p :: l, q :: r => s.equal m p q && s.equals m l r
  | _, _ => false

def pairEq : PLin → PLin → Bool
  | [], [] => true
  | (c, i) :: l, (d, j) :: r => Nat.beq i j && c == d && pairEq l r
  | _, _ => false

/-- The statement follows from fact `i` of its kind. -/
def St.hasAt (m : Nat) (s : St) (r : Nat) (f : Known) (i : Nat) : Bool :=
  match r, f.args with
  | 0, [a, b] => s.alg.equal m a b
  | 1, [a] => s.isNz m 64 a
  | _, _ =>
    match (s.bucket r).drop i with
    | [] => false
    | e :: _ => pairEq e.pt f.pt && e.bits == f.bits && s.alg.equals m e.args f.args

/-- For an equation, the number 1 says that it is to be read as one between lists of factors. -/
def St.hasAllAt (m : Nat) (s : St) (abs : Bool) (bits : List Sel) (pts : List PLin) (env : List Terms) :
    List Pat → List Nat → Bool
  | [], _ => true
  | f :: l, at' =>
    (bif Nat.beq f.rep 0 && Nat.beq (at'.headD 0) 1 then s.alg.eqFac m env f
      else s.hasAt m f.rep (s.inst m abs bits (s.fold (substL pts f.pt)) env f) (at'.headD 0)) &&
    hasAllAt m s abs bits pts env l at'.tail

/-- `St.apply` with the places of the premises. -/
def St.applyAt (c : Cfg) (sp : Spec) (i : Inst) (at' : List Nat) (outs : List Terms) (s : St) : Option St :=
  bif Nat.beq i.args.length sp.nArg && Nat.beq i.ghosts.length sp.nG && Nat.beq outs.length sp.nOut &&
      Nat.beq i.pts.length sp.nPt && (i.args ++ i.ghosts ++ outs).all (ok s.alg.N) &&
      Nat.blt 0 (s.alg.N % K) && Nat.blt (s.alg.N % K + sp.nH) K then
    (s.lookAll c sp.abs i.bits i.pts sp.looks).bind fun x =>
      let pts := i.pts ++ x.2
      bif x.1.hasAllAt c.m sp.abs i.bits pts (i.args ++ i.ghosts) sp.pre at' then
        let s₂ := (sp.forbid.map (substL pts)).foldl (St.forbid c (finPts c pts x.1 sp.pre)) x.1
        some (St.learnAll c sp.abs i.bits pts (i.args ++ i.ghosts ++ outs ++ fresh s₂.alg.N sp.nH) sp.post
          { s₂ with alg := { s₂.alg with N := s₂.alg.N + sp.nH } })
      else none
  else none

/-- Fact `i` of kind `r`, with other polynomials for its elements if these are given. -/
structure Keep where
  r : Nat
  i : Nat
  args : Option (List Terms)
  deriving Repr, Inhabited

def St.kept (m : Nat) (s : St) (k : Keep) : Option Known :=
  match (s.bucket k.r).drop k.i, k.args with
  | [], _ => none
  | e :: _, none => some e
  | e :: _, some a => bif s.alg.equals m e.args a then some { e with args := a } else none

/-- Products `r = a b`. -/
abbrev Held := List (Terms × Terms × Terms)

inductive Cmd where
  /-- go to this step -/
  | next (f : Arith.Net.FStep)
  /-- learn the equations of the step's program -/
  | inline (lean : Bool)
  | use (rule : Nat) (i : Inst) (at' : List Nat) (lean : Bool)
  | again (k : Keep)
  /-- note that `r = a b` -/
  | hold (r a b : Terms)
  /-- product `n` of those noted is not zero, so its factors are not -/
  | split (n : Nat)
  deriving Repr, Inhabited

structure Run where
  cur : Option Arith.Net.FStep
  s : St
  held : Held
  deriving Inhabited

def St.inlineM (c : Cfg) (o : Mode) (f : Arith.Net.FStep) (s : St) : Option (St × List Terms) :=
  match c.progs.lookup f.id with
  | none => none
  | some p =>
    (s.alg.linesM c.m o p.lines (f.args.map fun l => s.alg.reduce c.m (linP c.m l))).bind fun x =>
      bif Nat.beq p.outs.length f.n then
        some ({ s with alg := x.1.defineM c.m o (p.outs.map fun i => x.2.getD i []) f.base }, x.2)
      else none

/-- The state and the results on which a rule is to be applied. -/
def St.prepare (c : Cfg) (o : Mode) (cur : Option Arith.Net.FStep) (r : Nat) (i : Inst) (s : St) :
    Option (Spec × Inst × List Terms × St) :=
  match c.rules.drop r, cur with
  | .real id sp :: _, some f =>
    bif Nat.beq id f.id then
      some (sp, { i with args := f.args.map fun l => s.alg.reduce c.m (linP c.m l) }, outP f.base f.n, s)
    else none
  | .virt p sp :: _, _ =>
    (s.alg.linesM c.m o p.lines i.args).bind fun x =>
      some (sp, i, p.outs.map fun i => x.2.getD i [], { s with alg := x.1 })
  | _, _ => none

def Run.cmd (c : Cfg) (notes : Bool) (t : Run) : Cmd → Option Run
  | .next f => some { t with cur := some f, s := t.s.bump (f.base - 1) }
  | .inline l => t.cur.bind fun f => (t.s.inlineM c ⟨l, notes⟩ f).bind fun x => some { t with s := x.1 }
  | .use r i at' l =>
    (t.s.prepare c ⟨l, notes⟩ t.cur r i).bind fun x =>
      (x.2.2.2.applyAt c x.1 x.2.1 at' x.2.2.1).bind fun s => some { t with s }
  | .again k => (t.s.kept c.m k).bind fun e => some { t with s := t.s.learn c.m k.r e }
  | .hold r a b => bif t.s.alg.equal c.m r (mul c.m a b) then some { t with held := (r, a, b) :: t.held } else none
  | .split n =>
    match t.held.drop n with
    | [] => none
    | e :: _ =>
      bif t.s.isNz c.m 64 e.1 then
        some { t with s := (t.s.learn c.m 1 ⟨[], [], [t.s.alg.reduce c.m e.2.1]⟩).learn c.m 1 ⟨[], [], [t.s.alg.reduce c.m e.2.2]⟩ }
      else none

def Run.cmds (c : Cfg) : List Cmd → Run → Option Run
  | [], t => some t
  | a :: l, t => (t.cmd c false a).bind (cmds c l)

/-- All rules but those of the list are struck out. -/
def strike : List Rule → List Bool → List Rule
  | r :: l, b :: k => (bif b then r else .virt noProg { nArg := 0, post := [] }) :: strike l k
  | _, _ => []

def Cfg.only (c : Cfg) (l : List Bool) : Cfg := { c with rules := strike c.rules l }

/-- One step of stage `id` on all inputs, and its results. -/
def aloneAt (id nIn nOut : Nat) : List Arith.Net.FStep := [⟨id, (List.range nIn).map Arith.Net.Lin.var, nIn, nOut⟩]

def outsOf (nIn nOut : Nat) : List Arith.Net.Lin := (List.range nOut).map fun i => Arith.Net.Lin.var (nIn + i)

/-- Rules about single steps, each to be derived from the others and the steps. -/
def Cfg.ext (c : Cfg) (more : List (Nat × Spec)) : Cfg := { c with rules := c.rules ++ more.map fun e => .real e.1 e.2 }

/-! ## Between two lists of commands

What is known is put aside, in numbered places, and what the next commands need is fetched. -/

inductive Filed where
  | fact (r : Nat) (f : Known)
  | prod (r a b : Terms)
  deriving Inhabited

inductive Put where
  | fact (k : Keep)
  | zero (p : Terms)
  | prod (n : Nat)
  /-- the fact in place `n`, with other polynomials -/
  | again (n : Nat) (args : List Terms)
  deriving Repr, Inhabited

structure Move where
  put : List (Nat × Put)
  fetch : List Nat
  /-- drop all equations -/
  clear : Bool
  /-- the look-ups that are kept -/
  looks : List Nat
  deriving Repr, Inhabited

def Run.stored (m : Nat) (t : Run) (a : Trie Filed) : Put → Option Filed
  | .fact k => (t.s.kept m k).bind fun e => some (.fact k.r e)
  | .zero p => bif t.s.alg.equal m p [] then some (.fact 0 ⟨[], [], [p, []]⟩) else none
  | .prod n =>
    match t.held.drop n with
    | [] => none
    | e :: _ => some (.prod e.1 e.2.1 e.2.2)
  | .again n args =>
    match a.get n with
    | some (.fact r f) => bif t.s.alg.equals m f.args args then some (.fact r { f with args }) else none
    | _ => none

def Run.put (m : Nat) (t : Run) : List (Nat × Put) → Trie Filed → Option (Trie Filed)
  | [], a => some a
  | e :: l, a => (t.stored m a e.2).bind fun x => put m t l (a.set e.1 x)

def Run.fetch (m : Nat) (a : Trie Filed) : List Nat → Run → Run
  | [], t => t
  | i :: l, t =>
    match a.get i with
    | some (.fact r f) => fetch m a l { t with s := t.s.learn m r f }
    | some (.prod r x y) => fetch m a l { t with held := (r, x, y) :: t.held }
    | none => fetch m a l t

def pick {α : Type} (l : List α) : List Nat → List α
  | [] => []
  | i :: r => (l.drop i).take 1 ++ pick l r

def Alg.clear (s : Alg) : Alg := { s with rels := .empty, defs := .empty, prods := .empty, facs := .empty, byFac := .empty }

def Run.move (m : Nat) (t : Run) (a : Trie Filed) (v : Move) : Option (Run × Trie Filed) :=
  (t.put m v.put a).bind fun a => some (Run.fetch m a v.fetch
    ⟨t.cur, { t.s with alg := bif v.clear then t.s.alg.clear else t.s.alg, facts := .empty, looks := pick t.s.looks v.looks }, []⟩, a)

/-- The steps that the commands go through. -/
def stepsOf : List Cmd → List Arith.Net.FStep
  | [] => []
  | .next f :: l => f :: stepsOf l
  | _ :: l => stepsOf l

def Job.start (j : Job) (c : Cfg) : Run :=
  ⟨none, St.learnAll c true [] [[(1, 0)]] (outP 0 j.nIn) j.init
    ((St.start 1 [.look 0 .one []] []).push 2 ⟨[], [(1, 0)], []⟩), []⟩

/-- The schedule whose result the elements `res` represent, by fact `i`. -/
def Job.finish (j : Job) (c : Cfg) (res : List Arith.Net.Lin) (s : St) (i : Nat) : Option Schedule :=
  match (s.bucket j.rep).drop i with
  | [] => none
  | e :: _ =>
    bif e.bits.isEmpty && s.alg.equals c.m e.args (res.map (linP c.m)) &&
        wf (.lin e.pt [] :: s.steps) (s.len + 1) && c.tables.getD 0 default == ⟨1, []⟩ &&
        (Step.lin e.pt [] :: s.steps).reverse[0]? == some (.look 0 .one []) then
      some ⟨c.tables, (.lin e.pt [] :: s.steps).reverse, s.len⟩
    else none

def Spec.start (sp : Spec) (c : Cfg) : Run :=
  let s := St.start (sp.nPt + sp.looks.length) [] (lookRegs sp.nPt sp.looks)
  ⟨none, St.learnAll c true [] ((List.range (sp.nPt + sp.looks.length)).map fun i => [(1, i)])
    (outP 0 sp.nArg ++ fresh 1 sp.nG) (sp.forbid.map (fun l => { rep := 2, pt := l }) ++ sp.pre)
    { s with alg := { s.alg with N := 1 + sp.nG } }, []⟩

/-- The conclusions of the rule hold, with `h` for the elements that they say exist. -/
def Spec.finish (sp : Spec) (c : Cfg) (res : List Arith.Net.Lin) (s : St) (h : List Terms) (at' : List Nat) : Bool :=
  s.steps.isEmpty && (sp.looks.all fun l => l.base.all fun e => Nat.blt e.2 sp.nPt) && Nat.blt (1 + sp.nG) K &&
    Nat.beq h.length sp.nH && s.hasAllAt c.m true [] ((List.range (sp.nPt + sp.looks.length)).map fun i => [(1, i)])
      (outP 0 sp.nArg ++ fresh 1 sp.nG ++ res.map (linP c.m) ++ h) sp.post at'

end NistP.Link
