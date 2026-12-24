import NistP.Small.Check.Plan
import NistP.SmallBase.Check.Bits
/-! # Judges for units (not trusted: Small/Judge.lean).  Places are numbers of inputs; results are taken in order. -/
namespace NistP.Small
open Isa Isa.Sym NistP.Word NistP.SmallBase

/-- One table lookup: limbs results from out on are the entry that the wide bits from bit lo of input digit name, in the half table at the inputs table,
or bias less that if the digit is odd. -/
structure Seek where
  out : Nat
  digit : Nat
  lo : Nat
  size : Nat
  table : List Nat
  bias : Option (List W)
  wide : Nat
  deriving Repr, Inhabited

inductive Judge where
  | nothing
  | wrap (keep : List Nat) (parts : List Part)
  | most (parts : List Part)      -- the first results only
  | load (bytes : List (Nat × Nat))      -- input, lowest bit
  | store (ok : Nat) (a : List Nat) (n : Nat) (outs : List (Nat × Nat × Nat))      -- result, first byte, count
  | digits (u : List Nat) (columns lo top : Nat) (outs : List (Nat × Nat × Nat)) (mark : Option Bool)      -- of 16 bits, or of 15 below a tag bit
  | windows (u : List Nat) (n : Nat) (outs : List (Nat × Nat × Nat))
  | chain (parts : List Part) (picks : List Nat) (lanes : List (List (Nat × List Nat) × List (Nat × List Nat)))      -- parts may take results of earlier ones; the first results only
  | look (l : List Seek)
  | sign (digit lo : Nat) (a : List Nat) (neg cls wide : Nat)      -- a, or the base neg of a if the digit is odd
  deriving Repr, Inhabited

/-- Bit i of result j is as wanted, for the triples listed. -/
def givesAt (f : Fn) (want : List (Nat × Nat × Bits.Form)) : Bool :=
  let e := Bits.body ((List.range f.nIn).map fun k => Bits.make fun i => some (Bits.var (64 * k + i))).toArray f.body
  wfBody f.nIn f.body && want.all fun w => w.1 < f.outs.length && w.2.1 < 64 && (Bits.atom e (f.outs.getD w.1 (.c 0))).at w.2.1 == some w.2.2

/-- Bit k of the number in the words at pos. -/
def bitOf (pos : List Nat) (k : Nat) : Bits.Form := if k / 64 < pos.length then Bits.var (64 * pos.getD (k / 64) 0 + k % 64) else Bits.const false

def digitForm (u : List Nat) (c lo top j i : Nat) : Bits.Form :=
  let sign := bitOf u (c * top + j)
  if i = 0 then sign.not
  else if i - 1 < top - lo then ((bitOf u (c * (lo + (i - 1)) + j)).xor sign).not else Bits.const false

def fix (f : Fn) (i len v lo : Nat) : Option Fn := normAt false .nil 0 f f.nIn (fixBits [⟨i, lo, len⟩] v (idArgs f.nIn))

/-- The table lookup of a field: limbs, the place of limb j of entry i in a half table, the classes of what comes out without and with a sign, the bias. -/
structure Scans where
  limbs : Nat
  place : Nat → Nat → Nat → Nat
  plain : Nat
  signed : Nat
  bias : List W

def Seek.entry (T : Scans) (s : Seek) (e : Nat) : List Nat := (List.range T.limbs).map fun j => s.table.getD (T.place s.size e j) 0

def Seek.plainFn (T : Scans) (s : Seek) (nIn v : Nat) : Fn :=
  match s.bias, v % 2 with
  | some b, 1 => ⟨nIn, (b.zip (s.entry T (v / 2))).map fun x => .op .sub (.c x.1) (.n x.2) (.c 0), (List.range T.limbs).map fun k => .n (nIn + k)⟩
  | _, _ => ⟨nIn, [], (s.entry T (v / 2)).map .n⟩

def withBits (i lo len v : Nat) : Word.Arg := fit (whole (.n i)) lo ++ ⟨.c (BitVec.ofNat 64 v), 0, len⟩ :: Sym.skip (fit (whole (.n i)) 64) (lo + len)
/-- f and g on k inputs are the same where input i is a; base has the inputs as they are. -/
def sameBut (base : SEnv) (kb : Bool) (f g : Fn) (k i : Nat) (a : Word.Arg) : Bool :=
  let e := base.set i (ofSlices a)
  let r := symBody kb keepCall f.body [] k e (Bld.init k)
  let s := symBody kb keepCall g.body [] k e r.2
  match toAtoms (f.outs.map r.1.atom) s.2 with
  | none => false
  | some (x, b) => match toAtoms (g.outs.map s.1.atom) b with
    | none => false
    | some (y, b) => finish b && a.lt k && wfBody k g.body && x == y

def Seek.ok (T : Scans) (f : Fn) (s : Seek) : Bool :=
  s.out + T.limbs ≤ f.outs.length && s.table.all (· < f.nIn) && s.digit < f.nIn && 0 < f.nIn && 0 < s.size && allBelow (fun e => allBelow (fun j => T.place s.size e j < s.table.length) T.limbs) s.size && s.bias.all (· == T.bias) && (!s.bias.isSome || T.bias.length == T.limbs) &&
  [false, true].any fun kb => match (if kb then flattenBytes else flatten .nil 0) (f.pick (List.range' s.out T.limbs)) with
  | some h => h.nIn == f.nIn && s.wide ≤ 64 && wfBody h.nIn h.body &&
    let base := SEnv.setAll .nil 0 f.nIn (nodesFrom 0 f.nIn)
    allBelow (fun v => sameBut base kb h (s.plainFn T f.nIn v) f.nIn s.digit (withBits s.digit s.lo s.wide v)) (2 * s.size)
  | none => false

def Seek.lane (T : Scans) (s : Seek) : Lane :=
  { name := if s.bias.isSome then "scan.n" else "scan.x", ins := [.data s.size s.table, .bits s.digit s.lo s.wide],
    outs := [.elem (if s.bias.isSome then T.signed else T.plain) (List.range' s.out T.limbs) (.cast 0)] }

def grid (a b : Nat) : List (Nat × Nat) := (List.range a).flatMap fun i => (List.range b).map (i, ·)

/-- As many fields as fit to a word. -/
def packing (per n : Nat) : List (Nat × Nat × Nat) := (List.range ((n + per - 1) / per)).map fun k => (k, per * k, min per (n - per * k))
def packed (width : Nat) (l : List (Nat × Nat × Nat)) : List Out := l.map fun o => .fields o.1 ((List.range' o.2.1 o.2.2).map (width, ·))
/-- Bit i of field j is want j i, and j < n. -/
def givesFields (f : Fn) (width n : Nat) (l : List (Nat × Nat × Nat)) (want : Nat → Nat → Bits.Form) : Bool :=
  l.all (fun o => o.2.1 + o.2.2 ≤ n) && givesAt f (l.flatMap fun o => (grid o.2.2 width).map fun x => (o.1, width * x.1 + x.2, want (o.2.1 + x.1) x.2))
def marked (m : Nat) (l : List (Nat × Nat × Nat)) : List Out := l.map fun o => .fields o.1 ((List.range' o.2.1 o.2.2).flatMap fun j => [(15, j), (1, m)])
def byteBit (b : List (Nat × Nat)) (k : Nat) : Bits.Form :=
  if k / 8 < b.length then let e := b.getD (b.length - 1 - k / 8) (0, 0); Bits.var (64 * e.1 + (e.2 + k % 8)) else Bits.const false

def Expr.subst (env : List Expr) : Expr → Expr
  | .var i => env.getD i (.num 0)
  | .add a b => .add (a.subst env) (b.subst env) | .sub a b => .sub (a.subst env) (b.subst env) | .mul a b => .mul (a.subst env) (b.subst env)
  | e => e

/-- Elements by class and nodes, with their values -/
abbrev Linked := List ((Nat × List Nat) × Expr)
def Linked.arg (k : Linked) (a : List Nat) : Arg → Option Expr
  | .elem c pos => k.lookup (c, pos.map (a.getD · 0))
  | _ => none
/-- What the parts whose arguments are known give, from node n on, by the first lanes of their bases. -/
def Linked.through (base : Nat → List Lane) : Nat → List Part → Linked → Option Linked
  | _, [], k => some k
  | n, x :: r, k => match base x.base with
    | ⟨"", ins, [.elem c pos e], []⟩ :: _ => if pos = List.range x.width ∧ ins.all (·.below x.args.length) then
        through base (n + x.width) r ((ins.mapM (k.arg x.args)).elim k fun env => ((c, List.range' n x.width), e.subst env) :: k) else none
    | _ => none
def chainFn (nIn : Nat) (parts : List Part) (picks : List Nat) : Fn := ⟨nIn, wrapBody parts, picks.map .n⟩
/-- The lane from these arguments to these results -/
def chainLane (base : Nat → List Lane) (nIn : Nat) (parts : List Part) (picks : List Nat) (x : List (Nat × List Nat) × List (Nat × List Nat)) : Option Lane :=
  if x.1.all (·.2.all (· < nIn)) && x.2.all (·.2.all (· < picks.length)) then
    (Linked.through base nIn parts (x.1.zipIdx.map fun a => (a.1, .var a.2))).bind fun k =>
      (x.2.mapM fun a => (k.lookup (a.1, a.2.map (picks.getD · 0))).map (.elem a.1 a.2)).map fun o => { name := "", ins := x.1.map fun a => .elem a.1 a.2, outs := o }
  else none

def Judge.test (width : Nat → Nat) (base : Nat → List Lane) (T : Scans) (j : Judge) (t : Trie Fn) (f : Fn) : Option (List Lane × Fn) :=
  match j with
  | .nothing => some ([], f)
  | .wrap keep parts => wrapTest width base t 1000 keep parts f
  | .most parts =>
    let k := (parts.map (·.width)).sum
    if k ≤ f.outs.length then (wrapTest width base t 1000 [] parts (f.pick (List.range k))).map fun r => (r.1.filter (·.outs.all (·.below k)), f) else none
  | .load b =>
    if f.outs.length == 9 && b.length ≤ 72 && b.all (·.2 ≤ 56) && givesAt f ((grid 9 64).map fun x => (x.1, x.2, byteBit b (64 * x.1 + x.2))) then
      some ([{ name := "load", ins := b.map fun e => .bits e.1 e.2 8, outs := [.data 0 (List.range 9) 0] }], f)
    else none
  | .store ok a n outs =>
    if ok < f.nIn && outs.all (·.1 < f.outs.length) && (fix f ok 64 0 0).any (givesFields · 8 n outs fun _ _ => Bits.const false) &&
        (fix f ok 64 (2 ^ 64 - 1) 0).any (givesFields · 8 n outs fun j i => bitOf a (8 * (n - 1 - j) + i)) then
      some ([{ name := "store", ins := [.data 0 [ok], .data 0 a, .const n], outs := packed 8 outs }], f)
    else none
  | .digits u c lo top outs mark =>
    if top - lo < 15 && givesFields f 16 c outs (fun j i => if i = 15 then Bits.const (mark.getD false) else digitForm u c lo top j i) then
      some ([{ name := "digits", ins := [.const c, .const lo, .const top, .data 0 u], outs := mark.elim (marked c outs ++ packed 16 outs) fun b => marked (c + b.toNat) outs }], f)
    else none
  | .windows u n outs =>
    if givesFields f 16 n outs (fun j i => if i = 15 then Bits.const false else digitForm u 1 (6 * j) (6 * j + 5) 0 i) then
      some ([{ name := "windows", ins := [.const n, .data 0 u], outs := marked n outs ++ packed 16 outs }], f)
    else none
  | .chain parts picks lanes =>
    let g := chainFn f.nIn parts picks
    if parts.all (fun x => x.width == width x.base) && wfBody g.nIn g.body && picks.length ≤ f.outs.length && alike (without t 1000 []) 8 (f.pick (List.range picks.length)) g then
      (lanes.mapM (chainLane base f.nIn parts picks)).map (·, f)
    else none
  | .look l => if l.all (Seek.ok T f) then some (l.map (Seek.lane T), f) else none
  | .sign d lo a neg c wide =>
    let all := List.range a.length
    if 0 < wide && a.all (· < f.nIn) && width neg == a.length && (base neg).contains { name := "", ins := [.elem c all], outs := [.elem c all (.sub (.num 0) (.var 0))] } &&
        (fix f d 1 0 lo).any (sameFn .nil 0 · ⟨f.nIn, [], a.map .n⟩) && (fix f d 1 1 lo).any (sameFn t 8 · (wrapFn f.nIn [⟨neg, a, a.length⟩])) then
      some ([{ name := "sign", ins := [.bits d lo wide, .elem c a], outs := [.elem c all (.mul (.var 1) (.cast 0))] }], f)
    else none

def addTerm (x : Int × Expr) : List (Int × Expr) → List (Int × Expr)
  | [] => [x]
  | y :: r => if x.2 = y.2 then (x.1 + y.1, y.2) :: r else y :: addTerm x r
/-- c times the expression, added to a sum of products and variables -/
def Expr.terms (c : Int) : Expr → List (Int × Expr) → List (Int × Expr)
  | .add a b, l => a.terms c (b.terms c l) | .sub a b, l => a.terms c (b.terms (-c) l)
  | .num n, l => addTerm (c * n, .num 1) l | .mul (.num n) a, l => a.terms (c * n) l | a, l => addTerm (c, a) l
def Expr.sum (a : Expr) : List (Int × Expr) := (a.terms 1 []).filter (·.1 ≠ 0)
/-- a·(t − a) as a·t − a·a, if a is a sum -/
def Expr.spread (a b : Expr) : Option Expr := match (Expr.add a b).sum with
  | [(1, t)] => if 2 ≤ a.sum.length ∧ a.sum.length < b.sum.length then some (.sub (.mul a t) (.mul a a)) else none
  | _ => none
def Expr.regroup : Expr → Expr
  | .add a b => .add a.regroup b.regroup | .sub a b => .sub a.regroup b.regroup
  | .mul a b => let (a, b) := (a.regroup, b.regroup); (a.spread b <|> b.spread a).getD (.mul a b)
  | a => a
def Lane.regroup (L : Lane) : Lane := { L with outs := L.outs.map fun | .elem c q e => .elem c q e.regroup | o => o }

def Expr.zeroed (i : Nat) : Expr → Expr
  | .var j => if j = i then .num 0 else .var j
  | .add a b => .add (a.zeroed i) (b.zeroed i) | .sub a b => .sub (a.zeroed i) (b.zeroed i) | .mul a b => .mul (a.zeroed i) (b.zeroed i)
  | e => e

/-- The lane for the case that argument i consists of zeros. -/
def Lane.zeroed (L : Lane) (i : Nat) : Lane :=
  match L.ins[i]? with
  | some (.elem _ pos) => { L with ins := L.ins.set i (.const 0), outs := L.outs.map (fun | .elem c q e => .elem c q (e.zeroed i) | o => o), fixed := pos.map (·, 0) ++ L.fixed }
  | _ => L

/-- The lane, and those for one argument of zeros. -/
def Lane.zeros (L : Lane) : List Lane := L :: (List.range L.ins.length).map L.zeroed

/-- The function of a part, cut out of a unit (a search). -/
def cutOut (f : Fn) (at' : Nat) (x : Part) : Option Fn :=
  (normAt false .nil 0 (f.pick (List.range' at' x.width)) x.args.length
    ((List.range f.nIn).map fun i => if x.args.contains i then whole (.n (x.args.idxOf i)) else [])).bind (flatten .nil 0)

end NistP.Small
