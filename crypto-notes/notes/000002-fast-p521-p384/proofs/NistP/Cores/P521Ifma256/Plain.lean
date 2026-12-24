import NistP.Kernel.EitherSound
import NistP.Word.Lookup
import NistP.Word.Table
/-!
# Table lookups and masked choices as plain selections

Where a small function `h` with one result occurs in `g`, the statement that defines this result is replaced by a call
of a function that is equal to `h` (`abstractAt`); then a plainer definition of that function is inlined (`plain`).
In this way each word that is selected by permutations or masks under the control of the scalar becomes one `sel`
statement whose index is made of bits of the scalar.  The search for the patterns is not trusted.
-/
namespace NistP.Cores.P521Ifma256
open Isa Isa.Sym NistP.Word Std

def callsAt (base : Nat) : List (Nat × List Atom × List Atom) → Trie Stmt → Trie Stmt
  | [], t => t
  | (id, ins, [.n z]) :: r, t => callsAt base r (t.set z (.app (base + id) ins 1))
  | _ :: r, t => callsAt base r t

def replaceBody (t : Trie Stmt) : List Stmt → Nat → List Stmt → List Stmt
  | [], _, acc => acc.reverse
  | s :: r, i, acc =>
    match t.get i with
    | some s' => replaceBody t r (i + s.width) ((bif Nat.beq s.width s'.width then s' else s) :: acc)
    | none => replaceBody t r (i + s.width) (s :: acc)

/-- `g` with the results of the occurrences defined by calls of the functions `base + id`. -/
def abstractAt (g : Fn) (hs : List Fn) (base : Nat) (l : List Occ) : Option Fn :=
  match sitesOf g hs l with
  | none => none
  | some r =>
    let g' : Fn := ⟨g.nIn, replaceBody (callsAt base r .nil) g.body g.nIn [], g.outs⟩
    bif g.wf && g'.wf then some g' else none

structure Pattern where
  h : Fn
  h' : Fn
  groups : List (List Bits × List Nat)
  deriving Inhabited

/-- `(a or b) and v` in one operation, and in two. -/
def orAnd (v : W) : Pattern :=
  ⟨⟨2, [.op (.tern 0xa8) (.n 0) (.n 1) (.c v)], [.n 2]⟩,
   ⟨2, [.op .or (.n 0) (.n 1) (.c 0), .op .and (.n 2) (.c v) (.c 0)], [.n 3]⟩, []⟩

def Pattern.isOrAnd (p : Pattern) : Bool :=
  match p.h.body with
  | [.op _ _ _ (.c v)] => p.h == (orAnd v).h && p.h' == (orAnd v).h'
  | _ => false

/-- The sign of a word as a comparison, and as a shift. -/
def sign : Pattern := ⟨⟨1, [.op .lts (.n 0) (.c 0) (.c 0)], [.n 1]⟩, ⟨1, [.op .shr (.n 0) (.c 63) (.c 0)], [.n 1]⟩, []⟩

/-- The choice between `u` and `s` under the mask `m` (inputs 1, 2, 0) as `s xor ((u xor s) and m)`, and in one operation. -/
def choice (p q r : Bool) : Pattern :=
  ⟨⟨3, [.op .xor (.n (bif p then 1 else 2)) (.n (bif p then 2 else 1)) (.c 0), .op .and (.n (bif q then 3 else 0)) (.n (bif q then 0 else 3)) (.c 0),
      .op .xor (.n (bif r then 2 else 4)) (.n (bif r then 4 else 2)) (.c 0)], [.n 5]⟩,
   ⟨3, [.op (.tern 0xca) (.n 0) (.n 1) (.n 2)], [.n 3]⟩, []⟩

def known : List Pattern := sign :: [false, true].flatMap fun p => [false, true].flatMap fun q => [false, true].map (choice p q)

def Pattern.isKnown (p : Pattern) : Bool := known.any fun k => p.h == k.h && p.h' == k.h'

/-- Signs as shifts. -/
def unsignStmt : Stmt → Stmt
  | .op .lts a (.c 0#64) c => .op .shr a (.c 63) c
  | s => s

def unsign (f : Fn) : Fn := { f with body := f.body.map unsignStmt }

def patternsOk (l : List Pattern) : Bool := l.all fun p => p.isOrAnd || (p.isKnown || _root_.NistP.Word.Lanes.sameEither (unsign p.h) p.h' p.groups)

def plainTable (base : Nat) : List Pattern → Trie Fn
  | [] => .nil
  | p :: r => (plainTable (base + 1) r).set base p.h'

/-- The calls from number `base` on are the plain forms. -/
def withPlain (F : Calls) (base : Nat) (l : List Pattern) : Calls :=
  ⟨fun i x => if i < base then F.fn i x else ((l.getD (i - base) default).h'.eval F x), F.pre⟩

def noCalls (f : Fn) : Bool := callsBelow 0 f.body

def plain (g : Fn) (base : Nat) (l : List Pattern) (occs : List Occ) : Option Fn :=
  bif patternsOk l && l.all (fun p => noCalls p.h && noCalls p.h') && callsBelow base g.body then
    match abstractAt g (l.map (·.h)) base occs with
    | none => none
    | some a =>
      match flatten (plainTable base l) 1 a with
      | none => none
      | some r => bif callsBelow base r.body then some r else none
  else none

/-- The result of `plain`, without its checks. -/
def plainOf (g : Fn) (base : Nat) (l : List Pattern) (occs : List Occ) : Fn :=
  ((abstractAt g (l.map (·.h)) base occs).bind (flatten (plainTable base l) 1)).getD default

/-! ## The search -/

def stmtMap (g : Fn) : HashMap Nat Stmt := Id.run do
  let mut r := {}
  let mut k := g.nIn
  for s in g.body do
    if s.width = 1 then r := r.insert k s
    k := k + s.width
  pure r

/-- The nodes that depend on the inputs `ins` alone. -/
def dependsOnly (g : Fn) (ins : List Nat) : HashSet Nat := Id.run do
  let mut r : HashSet Nat := HashSet.ofList ins
  let mut k := g.nIn
  for s in g.body do
    if s.atoms.all (fun | .n i => r.contains i | _ => true) then
      for j in [0:s.width] do r := r.insert (k + j)
    k := k + s.width
  pure r

structure Cone where
  ins : Array Nat := #[]
  order : Array Nat := #[]
  seen : HashSet Nat := {}

/-- The statements below `k`, down to the nodes at which `stop parent node` holds. -/
partial def visit (m : HashMap Nat Stmt) (stop : Nat → Nat → Bool) (k : Nat) : StateM Cone Unit := do
  for a in m[k]!.atoms do
    if let .n i := a then
      if !(← get).seen.contains i then
        modify fun c => { c with seen := c.seen.insert i }
        if stop k i || !m.contains i then modify fun c => { c with ins := c.ins.push i } else visit m stop i
  modify fun c => { c with order := c.order.push k }

def coneFn (m : HashMap Nat Stmt) (c : Cone) (outs : List Atom) : Fn :=
  let ρ : HashMap Nat Nat := HashMap.ofList ((c.ins ++ c.order).toList.zipIdx)
  let f : Atom → Id Atom := fun | .n i => .n ρ[i]! | a => a
  ⟨c.ins.size, c.order.toList.map fun k => mapAtomsM f m[k]!, outs.map f⟩

/-- The part of `g` that computes `outs` from `ins` (in this order). -/
def part (g : Fn) (ins : List Nat) (outs : List Atom) : Fn :=
  let m := stmtMap g
  let act : StateM Cone Unit := outs.forM fun
    | .n k => do
      if !(← get).seen.contains k then
        modify fun c => { c with seen := c.seen.insert k }
        visit m (fun _ _ => false) k
    | _ => pure ()
  coneFn m (act.run { ins := ins.toArray, seen := HashSet.ofList ins }).2 outs

/-- `ctl`: nodes that depend on the scalar alone; `leaf`: those of them at which patterns end; `last`: leaves whose bits come last in an index. -/
def findPatterns (g : Fn) (ctl : HashSet Nat) (leaf : Nat → Bool) (last : Nat → Bool := fun _ => false) : Except String (List Pattern × List Occ) := do
  let m := stmtMap g
  let isOp (p : Stmt → Bool) : Atom → Bool := fun | .n i => (m[i]?.map p).getD false | _ => false
  let isSel : Stmt → Bool := fun | .sel .. => true | _ => false
  let isCtl : Atom → Bool := fun | .n i => ctl.contains i | _ => false
  let picked : Stmt → Bool := fun
    | .sel .. => true
    | .op .shr a b _ => isOp isSel a && isCtl b
    | .op .mux a _ _ => isCtl a
    | _ => false
  let halves : Stmt → Bool := fun | .cat l => l.any (isOp picked ·.src) | _ => false
  let inner (s : Stmt) := picked s || halves s
  let stop (p i : Nat) : Bool :=
    if ctl.contains i then leaf i else
      !(match m[p]!, m[i]? with
        | .op (.tern _) .., _ => false
        | .sel .., some (.cat _) => true
        | _, some s => inner s
        | _, none => false)
  -- the roots: masked choices, and selected words that are used by other statements
  let mut roots : HashSet Nat := {}
  let mut k := g.nIn
  for s in g.body do
    if !ctl.contains k then
      if let .op (.tern _) a b c := s then
        if [a, b, c].any isCtl then roots := roots.insert k
      if !inner s then
        for a in s.atoms do
          if let .n i := a then if !ctl.contains i && isOp inner a then roots := roots.insert i
    k := k + s.width
  let mut index : HashMap (Nat × List Stmt) Nat := {}
  let mut pats : Array Pattern := #[]
  let mut occs : Array Occ := #[]
  for z in roots.toArray.qsort (· < ·) do
    let c := ((visit m stop z).run {}).2
    let c := { c with ins := c.ins.filter (!last ·) ++ c.ins.filter last }
    let h := coneFn m c [.n z]
    let id ← match index[(h.nIn, h.body)]? with
      | some id => pure id
      | none => do
        let digits := c.ins.toList.zipIdx.filterMap fun (i, j) => if ctl.contains i then some j else none
        let (h', groups) ← (tabulate (unsign h) digits).mapError (s!"node {z}: " ++ ·)
        let some h' := flatten .nil 0 h' | throw "flatten"
        index := index.insert (h.nIn, h.body) pats.size
        pats := pats.push ⟨h, h', groups⟩
        pure (pats.size - 1)
    occs := occs.push ⟨id, c.ins.toList.map .n, c.order.toList⟩
  pure (pats.toList, occs.toList)

/-- Adds the occurrences of `orAnd`. -/
def withOrAnd (g : Fn) (r : List Pattern × List Occ) : List Pattern × List Occ := Id.run do
  let mut pats := r.1.toArray
  let mut occs := r.2.toArray
  let mut index : HashMap W Nat := {}
  for (k, s) in (stmtMap g).toList do
    if let .op (.tern 0xa8) (.n a) (.n b) (.c v) := s then
      if !index.contains v then
        index := index.insert v pats.size
        pats := pats.push (orAnd v)
      occs := occs.push ⟨index[v]!, [.n a, .n b], [k]⟩
  pure (pats.toList, occs.toList)

end NistP.Cores.P521Ifma256
