import Lean
import Lang.Syntax
/-! The command proc: programs in a readable form, elaborated to terms of Lang.Syntax. Files of programs open
Threshold.Lang.Notation. Nothing here is trusted: theorems and printers read the terms. -/
namespace Threshold.Lang.Notation
open Lean Meta Elab Command Term

declare_syntax_cat lexpr
declare_syntax_cat lstmt
declare_syntax_cat lword
declare_syntax_cat lassign

scoped syntax ident : lword
scoped syntax "mut" : lword
scoped syntax:max num : lexpr
scoped syntax:max ident : lexpr
scoped syntax:max "_" : lexpr
scoped syntax:max (name := eParen) "(" lexpr ")" : lexpr
scoped syntax:max (name := eTerm) "#" noWs "(" term ")" : lexpr
scoped syntax:max (name := eGet) ident noWs "[" lexpr "]" : lexpr
scoped syntax:max (name := eSlice) ident noWs "[" lexpr " :+ " lexpr "]" : lexpr
scoped syntax:max (name := eCall) ident noWs "(" lexpr,* ")" : lexpr
scoped syntax:75 (name := eNot) "~" lexpr:75 : lexpr
scoped syntax:70 (name := eB70) lexpr:70 (" * " <|> " / " <|> " % " <|> " *% ") lexpr:71 : lexpr
scoped syntax:65 (name := eB65) lexpr:65 (" + " <|> " - " <|> " +% " <|> " -% ") lexpr:66 : lexpr
scoped syntax:60 (name := eB60) lexpr:60 (" << " <|> " >> " <|> " <<% ") lexpr:61 : lexpr
scoped syntax:55 (name := eB55) lexpr:55 (" & ") lexpr:56 : lexpr
scoped syntax:50 (name := eB50) lexpr:50 (" ^ ") lexpr:51 : lexpr
scoped syntax:45 (name := eB45) lexpr:45 (" | ") lexpr:46 : lexpr
scoped syntax:40 (name := eB40) lexpr:41 (" < " <|> " <= " <|> " > " <|> " >= " <|> " == " <|> " != ") lexpr:41 : lexpr
scoped syntax:35 (name := eB35) lexpr:35 (" && ") lexpr:36 : lexpr
scoped syntax:30 (name := eB30) lexpr:30 (" || ") lexpr:31 : lexpr

syntax lblock := "{" lstmt* "}"
scoped syntax (name := sLet) "let " ident (" : " lword+)? " := " lexpr ";" : lstmt
scoped syntax (" := " <|> " += " <|> " -= " <|> " ^= " <|> " |= " <|> " &= " <|> " +%= " <|> " -%= ") : lassign
scoped syntax (name := sSet) lexpr:max lassign lexpr ";" : lstmt
scoped syntax (name := sDo) lexpr:max ";" : lstmt
scoped syntax (name := sReveals) ident lexpr:max " := " lexpr:max ";" : lstmt
scoped syntax (name := sXof) ident ident lexpr:max ws "(" lexpr,* ")" ";" : lstmt
scoped syntax (name := sCommit) ident noWs "(" lexpr " := " lexpr ", " ident ")" ";" : lstmt
scoped syntax (name := sFor) "for " ident " in " lexpr ".." lexpr lblock : lstmt
scoped syntax (name := sUnroll) "unroll " ident " in " lexpr ".." lexpr lblock : lstmt
scoped syntax (name := sIf) "if " lexpr lblock (" else " (lblock <|> lstmt))? : lstmt
scoped syntax (name := sLocal) "local " ident " : " lword+ "[" lexpr "]" ";" : lstmt
scoped syntax (name := sReturn) "return " lexpr ";" : lstmt
syntax lparam := "(" ident+ " : " lword+ ("[" (lexpr)? "]")? ")"
scoped syntax (name := cProc) (docComment)? "proc " ident lparam* (" : " ident)? lblock : command

structure ArrI where
  name : String
  w : W
  lab : Lab
  size : Option Nat
  out : Bool
  fixed : Bool := true
  deriving Inhabited
structure VarI where
  name : String
  w : W
  lab : Lab
  fixed : Bool
  index : Bool := false
  deriving Inhabited
/-- What a caller must know: the order of the parameters (true: array), their types, the type of the result. -/
structure Info where
  order : List Bool
  scalars : List VarI
  arrays : List ArrI
  resW : Option W
  resLab : Lab
  deriving Inhabited
initialize infoExt : MapDeclarationExtension Info ← mkMapDeclarationExtension

inductive E
  | lit (n : Nat) | var (x : Nat) | len (a : Nat) | get (a : Nat) (i : E) | tab (T : Name) (w : W) (i : E)
  | bin (op : Op) (w : W) (a b : E) | sel (c a b : E) | low (w : W) (e : E) | fit (w : W) (e : E)
  deriving Inhabited
structure Sl where
  a : Nat
  off : E
  len : E
  deriving Inhabited
inductive S
  | skip | seq (a b : S) | set (x : Nat) (e : E) | put (a : Nat) (i e : E) | ite (c : E) (a b : S)
  | for (i : Nat) (lo hi : E) (b : S) | call (f : Name) (inf : Info) (x : Option Nat) (args : List E) (arrs : List Sl)
  | xof (d : Name) (dst : Sl) (parts : List Sl) | reveal (x : Nat) (e : E) | reveals (d s : Sl)
  | commit (a n : Sl) (b : Nat) | reply (a b : Sl) | stop
  deriving Inhabited

def wmax (a b : W) : W := if a.bits < b.bits then b else a
def ljoin : Lab → Lab → Lab
  | .sec, _ | _, .sec => .sec
  | .any, _ | _, .any => .any
  | _, _ => .pub
def litW (n : Nat) : W := if n < 2 ^ 8 then .u8 else if n < 2 ^ 16 then .u16 else if n < 2 ^ 32 then .u32 else .u64
def isCmp : Op → Bool | .lt | .le | .eq | .ne => true | _ => false

structure State where
  vars : Array VarI := #[]
  arrs : Array ArrI := #[]
  /-- names of the source for arrays -/
  arrNames : Array Name := #[]
  pre : Array S := #[]
  /-- indices of unrolled loops -/
  consts : List (Name × Nat) := []
abbrev M := StateRefT State TermElabM
abbrev Scope := List (Name × Nat)

def width (st : State) : E → W
  | .lit n => litW n | .var x => st.vars[x]!.w | .len _ => .u64 | .get a _ => st.arrs[a]!.w | .tab _ w _ => w
  | .bin op w _ _ => if isCmp op then .u8 else w
  | .sel _ a b => wmax (width st a) (width st b) | .low w _ | .fit w _ => w

def fresh (base : String) : M String := do
  let st ← get
  let env ← getEnv; let ns ← getCurrNamespace; let od ← getOpenDecls; let o ← getOptions
  let glob (s : String) := (ResolveName.resolveGlobalName env o ns od (.mkSimple s)).any fun (n, _) => match env.find? n with
    | some c => c.type.isConstOf ``Proc || c.type.isConstOf ``Table
    | none => false
  let used (s : String) := st.vars.any (·.name == s) || st.arrs.any (·.name == s) || glob s
  if !used base then return base
  let mut k := 2 + (st.vars.filter (·.name.startsWith s!"{base}_")).size
  while used s!"{base}_{k}" do k := k + 1
  return s!"{base}_{k}"
def plain (id : Syntax) : M String := do
  let s := id.getId.eraseMacroScopes.toString (escape := false)
  unless s.all (fun c => c.isAlphanum || c == '_') do throwErrorAt id "names consist of ASCII letters, digits and _"
  return s
def newVar (base : String) (w : W) (lab : Option Lab) (index := false) : M Nat := do
  let name ← fresh base
  modifyGet fun st => (st.vars.size, { st with vars := st.vars.push ⟨name, w, lab.getD .pub, lab.isSome, index⟩ })

def natOf (ref : Syntax) (e : Lean.Expr) : TermElabM Nat := do
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (← instantiateMVars e))
  let some n := v.rawNatLit? <|> v.nat? <|> (if v.isConstOf ``Nat.zero then some 0 else none)
    | throwErrorAt ref "this does not evaluate to a number: {v}"
  return n
def wOfName? : Name → Option W
  | `u8 => some .u8 | `u16 => some .u16 | `u32 => some .u32 | `u64 => some .u64 | _ => none
def tableW (ref : Syntax) (T : Name) : TermElabM W := do
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkApp (mkConst ``Table.w) (mkConst T)))
  let some w := wOfName? v.constName!.componentsRev.head! | throwErrorAt ref "no width of table"
  return w
/-- The words of a type: mut, a label, a width. -/
def typeOf (ws : Array Syntax) : TermElabM (Bool × Option Lab × W) := do
  let mut o := false; let mut l := none; let mut w := none
  for x in ws do
    let y := x[0]
    if y.isAtom then o := true
    else match y.getId with
      | `pub => l := some Lab.pub | `sec => l := some Lab.sec | `any => l := some Lab.any
      | n => match wOfName? n with
        | some v => w := some v
        | none => throwErrorAt x "expected mut, pub, sec, any, u8, u16, u32 or u64"
  let some v := w | throwErrorAt ws[0]! "a width is missing (u8, u16, u32, u64)"
  return (o, l, v)
def arrOf? (id : Syntax) : M (Option Nat) := do return (← get).arrNames.idxOf? id.getId
def arrOf (id : Syntax) : M Nat := do
  let some a ← arrOf? id | throwErrorAt id "no array {id.getId} in this procedure"
  return a
def constOf (id : Syntax) : TermElabM (Name × Lean.Expr) := do
  let n ← try realizeGlobalConstNoOverloadWithInfo id catch _ => throwErrorAt id "unknown name {id.getId}"
  return (n, ← whnfD (← inferType (mkConst n)))
def infoOf (id : Syntax) : TermElabM (Name × Info) := do
  let (n, _) ← constOf id
  let some i := infoExt.find? (← getEnv) n | throwErrorAt id "{n} is not a procedure"
  return (n, i)

def opOf (s : String) : Op × Bool :=
  match s.trimAscii.toString with
  | "*" => (.mul, false) | "/" => (.div, false) | "%" => (.mod, false) | "*%" => (.wmul, false)
  | "+" | "+=" => (.add, false) | "-" | "-=" => (.sub, false) | "+%" | "+%=" => (.wadd, false) | "-%" | "-%=" => (.wsub, false)
  | "<<" => (.shl, false) | ">>" => (.shr, false) | "<<%" => (.wshl, false)
  | "&" | "&&" | "&=" => (.and, false) | "^" | "^=" => (.xor, false) | "|" | "||" | "|=" => (.or, false)
  | "<" => (.lt, false) | "<=" => (.le, false) | ">" => (.lt, true) | ">=" => (.le, true)
  | "==" => (.eq, false) | _ => (.ne, false)
partial def atomOf (s : Syntax) : String := match s with
  | .atom _ v => v
  | _ => if s.getNumArgs > 0 then atomOf s[0] else ""
def isBin (k : Name) : Bool := [``eB70, ``eB65, ``eB60, ``eB55, ``eB50, ``eB45, ``eB40, ``eB35, ``eB30].contains k
def isShift : Op → Bool | .shl | .wshl | .shr | .rotl => true | _ => false
def fold (op : Op) (a b : Nat) : Option Nat :=
  match op with
  | .add => some (a + b) | .sub => if b ≤ a then some (a - b) else none | .mul => some (a * b)
  | .shl => if b < 64 then some (a <<< b) else none | .shr => if b < 64 then some (a >>> b) else none
  | .div => if b = 0 then none else some (a / b) | .mod => if b = 0 then none else some (a % b)
  | .and => some (a &&& b) | .or => some (a ||| b) | .xor => some (a ^^^ b) | _ => none
def mkLit (ref : Syntax) (n : Nat) : TermElabM E := do
  if n ≥ 2 ^ 64 then throwErrorAt ref "the literal {n} exceeds 64 bits"
  return .lit n
def coerce (ref : Syntax) (e : E) (w : W) : M E := do
  if (width (← get) e).bits ≤ w.bits then return e
  if let .lit n := e then throwErrorAt ref "the literal {n} exceeds {w.bits} bits"
  return .fit w e
def fitOf? : Name → Option W
  | `fit8 => some .u8 | `fit16 => some .u16 | `fit32 => some .u32 | _ => none
def lowOf? : Name → Option W
  | `low8 => some .u8 | `low16 => some .u16 | `low32 => some .u32 | _ => none
/-- Widens the operations at the top of an expression to the width that the place asks. -/
def widen (st : State) (w : W) : E → E
  | .bin op v a b =>
    if isCmp op || op == .mulhi || op == .rotl then .bin op v a b
    else
      let u := wmax v w
      let b' := match op, b with
        | .xor, .low _ (.lit _) => .low u (.lit 0)
        | _, _ => if isShift op then b else widen st u b
      .bin op u (widen st u a) b'
  | .sel c a b => let u := wmax w (wmax (width st a) (width st b)); .sel c (widen st u a) (widen st u b)
  | e => e
/-- The word of all ones stands as low w 0 until its width is known. -/
def finish (st : State) : E → E
  | .bin op w a b => .bin op w (finish st a) (match op, b with | .xor, .low u (.lit _) => .lit (u.lim - 1) | _, _ => finish st b)
  | .sel c a b => .sel (finish st c) (finish st a) (finish st b)
  | .get a i => .get a (finish st i) | .tab T w i => .tab T w (finish st i)
  | .low w e => if (width st e).bits ≤ w.bits then finish st e else .low w (finish st e)
  | .fit w e => .fit w (finish st e)
  | e => e

mutual
/-- An expression at its own width, not yet widened. -/
partial def raw (Γ : Scope) (s : Syntax) : M E := withRef s do
  let k := s.getKind
  if k == ``eParen then raw Γ s[1]
  else if k == ``eTerm then
    mkLit s (← natOf s (← elabTermEnsuringType s[2] (mkConst ``Nat) >>= fun e => do synthesizeSyntheticMVarsNoPostponing; pure e))
  else if k == ``eGet then
    let i ← at_ Γ s[2] .u64
    if let some a ← arrOf? s[0] then return .get a i
    let (n, t) ← constOf s[0]
    unless t.isConstOf ``Table do throwErrorAt s[0] "{n} is neither an array nor a table"
    return .tab n (← tableW s n) i
  else if k == ``eSlice then throwError "a slice stands where a word is expected"
  else if k == ``eNot then
    let a ← raw Γ s[1]; let w := width (← get) a
    return .bin .xor w a (.low w (.lit 0))
  else if isBin k then
    let (op, swap) := opOf (atomOf s[1])
    binary op (← raw Γ s[0]) (← raw Γ s[2]) swap
  else if k == ``eCall then
    let f := s[0].getId; let as := s[2].getSepArgs
    let need (n : Nat) : M Unit := unless as.size == n do throwError "{f} takes {n} arguments"
    if f == `len then
      need 1
      let id := as[0]![0]
      if let some a ← arrOf? id then return .len a
      let (n, _) ← constOf id
      mkLit s (← natOf s (mkApp2 (mkConst ``Array.size [0]) (mkConst ``Nat) (mkApp (mkConst ``Table.data) (mkConst n))))
    else if f == `lit then
      need 1
      let .tab T _ (.lit i) ← raw Γ as[0]! | throwError "lit takes an entry of a table at a constant index"
      mkLit s (← natOf s (mkApp4 (mkConst ``Array.getD [0]) (mkConst ``Nat) (mkApp (mkConst ``Table.data) (mkConst T)) (mkRawNatLit i) (mkRawNatLit (2 ^ 64))))
    else if f == `sel then
      need 3
      let c ← raw Γ as[0]!; let a ← raw Γ as[1]!; let b ← raw Γ as[2]!
      return widen (← get) .u8 (.sel c a b)
    else if f == `mulhi then need 2; binary .mulhi (← raw Γ as[0]!) (← raw Γ as[1]!) false
    else if f == `rotl then need 2; binary .rotl (← raw Γ as[0]!) (← raw Γ as[1]!) false
    else if let some w := lowOf? f then
      need 1
      let e := widen (← get) w (← raw Γ as[0]!)
      if let .lit n := e then return .lit (n % w.lim)
      return .low w e
    else if let some w := fitOf? f then
      need 1
      let e := widen (← get) w (← raw Γ as[0]!)
      if let .lit n := e then
        if n < w.lim then return e else throwError "the literal {n} exceeds {w.bits} bits"
      return .fit w e
    else if f == `reveal then throwError "reveal(e) stands alone on the right of an assignment"
    else
      let (n, inf) ← infoOf s[0]
      let some w := inf.resW | throwError "{n} returns nothing"
      if inf.arrays.any (·.out) then throwError "a call that writes arrays stands alone on the right of an assignment"
      let (args, arrs) ← callArgs Γ s n inf
      let x ← newVar s!"{n.componentsRev.head!}_r" w none
      modify fun st => { st with pre := st.pre.push (.call n inf (some x) args arrs) }
      return .var x
  else if s[0].isIdent then
    if let some n := (← get).consts.lookup s[0].getId then return .lit n
    if let some x := Γ.lookup s[0].getId then return .var x
    if (← arrOf? s[0]).isSome then throwError "an array stands where a word is expected"
    let (n, t) ← constOf s[0]
    unless t.isConstOf ``Nat do throwError "{n} is not a variable in scope and not a constant of type Nat"
    mkLit s (← natOf s (mkConst n))
  else if let some n := s[0].isNatLit? then mkLit s n
  else throwError "this cannot stand here"
partial def binary (op : Op) (a b : E) (swap : Bool) : M E := do
  let (a, b) := if swap then (b, a) else (a, b)
  if let (.lit x, .lit y) := (a, b) then
    if let some v := fold op x y then return ← mkLit (← getRef) v
  let st ← get
  if isShift op then return .bin op (width st a) a b
  let w := wmax (width st a) (width st b)
  return .bin op w (widen st w a) (widen st w b)
/-- An expression for a place of width w. -/
partial def at_ (Γ : Scope) (s : Syntax) (w : W) : M E := do
  let e ← raw Γ s
  let st ← get
  coerce s (finish st (widen st w e)) w
partial def sliceOf (Γ : Scope) (s : Syntax) (size : Option Nat) (static := false) (like : Option E := none) : M Sl := withRef s do
  if s.getKind == ``eGet then
    let a ← arrOf s[0]
    unless s[2].getNumArgs == 1 && s[2][0].isIdent do throwError "expected an array, a slice a[off :+ len] or a field a[f]"
    let (n, t) ← constOf s[2][0]
    unless t.isAppOf ``Prod do throwError "a field is a constant of type Nat × Nat (offset, length)"
    let N := Lean.mkConst ``Nat
    return ⟨a, .lit (← natOf s (mkApp3 (mkConst ``Prod.fst [0, 0]) N N (mkConst n))),
      .lit (← natOf s (mkApp3 (mkConst ``Prod.snd [0, 0]) N N (mkConst n)))⟩
  if s.getKind == ``eSlice then
    let a ← arrOf s[0]
    let off ← at_ Γ s[2] .u64
    if s[4][0].isAtom && atomOf s[4] == "_" && s[4].getNumArgs == 1 then
      if let some l := like then return ⟨a, off, l⟩
      let some n := size | throwError "the length _ is known only for a parameter of fixed size"
      return ⟨a, off, .lit n⟩
    return ⟨a, off, ← at_ Γ s[4] .u64⟩
  else if s.getNumArgs == 1 && s[0].isIdent then
    let a ← arrOf s[0]
    match static, (← get).arrs[a]!.size with
    | true, some n => return ⟨a, .lit 0, .lit n⟩
    | _, _ => return ⟨a, .lit 0, .len a⟩
  else throwError "expected an array or a slice a[off :+ len]"
partial def callArgs (Γ : Scope) (s : Syntax) (f : Name) (inf : Info) : M (List E × List Sl) := do
  let as := s[2].getSepArgs
  unless as.size == inf.order.length do throwErrorAt s "{f} takes {inf.order.length} arguments"
  let mut args := #[]; let mut arrs := #[]
  for (a, isArr) in as.toList.zip inf.order do
    if isArr then
      let p := inf.arrays[arrs.size]!
      let x ← sliceOf Γ a p.size
      let q := (← get).arrs[x.a]!
      unless q.w == p.w do throwErrorAt a "the parameter {p.name} of {f} has words of {p.w.bits} bits"
      if p.out && !q.out then throwErrorAt a "{f} writes this array, which is read-only here"
      if let (some n, .len _, some k) := (p.size, x.len, q.size) then
        unless n == k do throwErrorAt a "the parameter {p.name} of {f} has length {n}, this array {k}"
      arrs := arrs.push x
    else args := args.push (← at_ Γ a inf.scalars[args.size]!.w)
  for (x, p) in arrs.toList.zip inf.arrays do
    if p.out && (arrs.filter (·.a == x.a)).size > 1 then throwErrorAt s "an array that the call writes stands twice among its arguments"
  return (args.toList, arrs.toList)
end

def flat : S → List S
  | .seq a b => flat a ++ flat b
  | s => [s]
def chain : List S → S
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (chain r)
def seqs (l : List S) : S := chain (l.flatMap flat)
def takePre : M (List S) := modifyGet fun st => (st.pre.toList, { st with pre := #[] })
partial def unparen (s : Syntax) : Syntax := if s.getKind == ``eParen then unparen s[1] else s
def isUserCall (s : Syntax) : Bool :=
  s.getKind == ``eCall && !([`len, `lit, `sel, `mulhi, `rotl, `low8, `low16, `low32, `fit8, `fit16, `fit32, `reveal].contains s[0].getId)

/-- x := rhs, for a variable whose slot comes from mk once the right side is read. -/
def assign (Γ : Scope) (rhs : Syntax) (w? : Option W) (mk : W → Bool → M Nat) : M (Nat × S) := withRef rhs do
  let r := unparen rhs
  if r.getKind == ``eCall && r[0].getId == `reveal then
    let #[a] := r[2].getSepArgs | throwError "reveal takes one argument"
    let e ← match w? with
      | some w => at_ Γ a w
      | none => do let e ← raw Γ a; pure (finish (← get) e)
    let x ← mk (w?.getD (width (← get) e)) true
    return (x, .reveal x e)
  if isUserCall r then
    let (n, inf) ← infoOf r[0]
    let some v := inf.resW | throwError "{n} returns nothing"
    let (args, arrs) ← callArgs Γ r n inf
    let w := w?.getD v
    if v.bits ≤ w.bits then
      let x ← mk w false
      return (x, .call n inf (some x) args arrs)
    let y ← newVar s!"{n.componentsRev.head!}_r" v none
    modify fun st => { st with pre := st.pre.push (.call n inf (some y) args arrs) }
    let x ← mk w false
    return (x, .set x (.fit w (.var y)))
  match w? with
  | some w => let e ← at_ Γ rhs w; let x ← mk w false; return (x, .set x e)
  | none =>
    let e ← raw Γ rhs
    let e := finish (← get) e
    let st ← get
    let w := match e with | .lit _ => W.u64 | _ => width st e
    let x ← mk w false; return (x, .set x e)

mutual
partial def block (Γ : Scope) (ss : List Syntax) : M (List S) := do
  match ss with
  | [] => return []
  | s :: r =>
    let (Γ', c) ← stmt Γ s
    let pre ← takePre
    return pre ++ c :: (← block Γ' r)
partial def inner (Γ : Scope) (b : Syntax) : M S := do
  let pre ← takePre
  let c ← if b.getKind == ``lblock then block Γ b[1].getArgs.toList else block Γ [b]
  modify fun st => { st with pre := pre.toArray }
  return seqs c
partial def stmt (Γ : Scope) (s : Syntax) : M (Scope × S) := withRef s do
  let k := s.getKind
  if k == choiceKind then stmt Γ s[0]
  else if k == ``sLet then
    let (w?, l?) ← if s[2].isNone then pure (none, none) else do
      let (_, l, w) ← typeOf s[2][1].getArgs; pure (some w, l)
    let name ← plain s[1]
    let (x, c) ← assign Γ s[4] w? fun w rev => newVar name w (if rev then some .pub else l?)
    return ((s[1].getId, x) :: Γ, c)
  else if k == ``sSet then
    let lhs := s[0]; let o := (atomOf s[1]).trimAscii.toString
    let upd (old : E) (w : W) : M E := do
      let e ← binary (opOf o).1 old (← raw Γ s[2]) false
      let st ← get
      coerce s[2] (finish st (widen st w e)) w
    if lhs.getKind == ``eGet then
      let a ← arrOf lhs[0]
      let A := (← get).arrs[a]!
      unless A.out do throwErrorAt lhs "{A.name} is read-only"
      let i ← at_ Γ lhs[2] .u64
      if o != ":=" then return (Γ, .put a i (← upd (.get a i) A.w))
      let r := unparen s[2]
      if isUserCall r || (r.getKind == ``eCall && r[0].getId == `reveal) then
        let base := s!"{r[0].getId.componentsRev.head!}_r"
        let (x, c) ← assign Γ r (some A.w) fun w rev => newVar base w (if rev then some .pub else none)
        modify fun st => { st with pre := st.pre.push c }
        return (Γ, .put a i (.var x))
      return (Γ, .put a i (← at_ Γ s[2] A.w))
    else if lhs.getNumArgs == 1 && lhs[0].isIdent then
      let some x := Γ.lookup lhs[0].getId | throwErrorAt lhs "no variable {lhs[0].getId} in scope"
      let v := (← get).vars[x]!
      if v.index then throwErrorAt lhs "a loop index is not assigned"
      if o != ":=" then return (Γ, .set x (← upd (.var x) v.w))
      let (_, c) ← assign Γ s[2] (some v.w) fun _ rev => do
        if rev then modify fun st => { st with vars := st.vars.modify x fun v => if v.fixed then v else { v with fixed := true, lab := .pub } }
        pure x
      return (Γ, c)
    else throwErrorAt lhs "expected a variable or an entry a[i]"
  else if k == ``sDo then
    let e := s[0]
    if e.getKind == ``eCall then
      if e[0].getId == `reply then
        match e[2].getSepArgs with
        | #[a] => let x ← sliceOf Γ a none; return (Γ, .reply x ⟨x.a, .lit 0, .lit 0⟩)
        | #[a, b] => return (Γ, .reply (← sliceOf Γ a none) (← sliceOf Γ b none))
        | _ => throwError "reply takes one or two slices"
      if e[0].getId == `commit then
        let #[a, b] := e[2].getSepArgs | throwError "write commit(pub, sec); or commit(pub[off :+ n] := src[off :+ n], sec);"
        let a ← arrOf a[0]; let b ← arrOf b[0]
        return (Γ, .commit ⟨a, .lit 0, .lit 0⟩ ⟨b, .lit 0, .lit 0⟩ b)
      let (n, inf) ← infoOf e[0]
      let (args, arrs) ← callArgs Γ e n inf
      return (Γ, .call n inf none args arrs)
    else if e[0].isIdent && e[0].getId == `stop then return (Γ, .stop)
    else if e[0].isIdent && e[0].getId == `skip then return (Γ, .skip)
    else throwError "expected a call, stop or skip"
  else if k == ``sCommit then
    unless s[0].getId == `commit do throwErrorAt s[0] "expected commit"
    let d ← sliceOf Γ s[2] none
    return (Γ, .commit d (← sliceOf Γ s[4] none (like := d.len)) (← arrOf s[6]))
  else if k == ``sReveals then
    unless s[0].getId == `reveal do throwErrorAt s[0] "expected reveal"
    let d ← sliceOf Γ s[1] none
    return (Γ, .reveals d (← sliceOf Γ s[3] none (like := d.len)))
  else if k == ``sXof then
    unless s[0].getId == `xof do throwErrorAt s[0] "expected xof"
    let d := s[1].getId
    unless [`shake256, `shake128, `cshake].contains d do throwErrorAt s[1] "expected shake256, shake128 or cshake"
    let parts ← s[4].getSepArgs.toList.mapM (sliceOf Γ · none)
    let dst ← sliceOf Γ s[2] none (static := true)
    for x in dst :: parts do
      unless (← get).arrs[x.a]!.w == .u8 do throwError "xof works on arrays of bytes"
    unless (← get).arrs[dst.a]!.out do throwErrorAt s[2] "this array is read-only"
    return (Γ, .xof (``Dom ++ d) dst parts)
  else if k == ``sFor then
    let lo ← at_ Γ s[3] .u64
    let hi ← at_ Γ s[5] .u64
    let name ← plain s[1]
    let st ← get
    let old := (List.range st.vars.size).find? fun x => st.vars[x]!.index && st.vars[x]!.name == name && !Γ.any (·.2 == x)
    let i ← match old with | some x => pure x | none => newVar name .u64 (some .pub) (index := true)
    return (Γ, .for i lo hi (← inner ((s[1].getId, i) :: Γ) s[6]))
  else if k == ``sUnroll then
    let (.lit lo, .lit hi) := (← at_ Γ s[3] .u64, ← at_ Γ s[5] .u64) | throwError "the bounds of unroll are constants"
    let mut cs := #[]
    for i in [lo:hi] do
      modify fun st => { st with consts := (s[1].getId, i) :: st.consts }
      cs := cs.push (← inner Γ s[6])
      modify fun st => { st with consts := st.consts.tail }
    return (Γ, seqs cs.toList)
  else if k == ``sIf then
    let c ← raw Γ s[1]
    let c := finish (← get) c
    let a ← inner Γ s[2]
    let b ← if s[3].isNone then pure .skip else do
      let e := s[3][1]
      unless e.getKind == ``lblock || e.getKind == ``sIf do throwErrorAt e "expected a block or if after else"
      inner Γ e
    return (Γ, .ite c a b)
  else if k == ``sLocal then throwError "local arrays stand at the top of the procedure"
  else if k == ``sReturn then throwError "return is the last statement of the procedure"
  else throwError "unknown statement"
end

/-! Inference of labels: the least labels under which no assignment lowers a value. -/
def labE (st : State) : E → Lab
  | .lit _ | .len _ => .pub
  | .var x => st.vars[x]!.lab
  | .get a i => ljoin st.arrs[a]!.lab (labE st i)
  | .tab _ _ i => labE st i
  | .bin _ _ a b => ljoin (labE st a) (labE st b)
  | .sel c a b => ljoin (labE st c) (ljoin (labE st a) (labE st b))
  | .low _ e | .fit _ e => labE st e
def raiseV (st : State) (x : Nat) (l : Lab) : State :=
  { st with vars := st.vars.modify x fun v => if v.fixed then v else { v with lab := ljoin v.lab l } }
def raiseA (st : State) (a : Nat) (l : Lab) : State :=
  { st with arrs := st.arrs.modify a fun v => if v.fixed then v else { v with lab := ljoin v.lab l } }
def pass (st : State) : S → State
  | .seq a b | .ite _ a b => pass (pass st a) b
  | .set x e => raiseV st x (labE st e)
  | .put a _ e => raiseA st a (labE st e)
  | .for _ _ _ b => pass st b
  | .call _ inf x args arrs =>
    let l := (inf.scalars.zip args).foldl (fun l (p, e) => if p.lab == .any then ljoin l (labE st e) else l) Lab.pub
    let l := (inf.arrays.zip arrs).foldl (fun l (p, r) => if p.lab == .any then ljoin l st.arrs[r.a]!.lab else l) l
    let res (p : Lab) : Lab := if p == .any then l else p
    let st := (inf.arrays.zip arrs).foldl (fun st (p, r) => if p.out then raiseA st r.a (res p.lab) else st) st
    match x with | some x => raiseV st x (res inf.resLab) | none => st
  | .xof _ d ps => raiseA st d.a (ps.foldl (fun l p => ljoin l st.arrs[p.a]!.lab) .pub)
  | _ => st
partial def infer (st : State) (c : S) : State :=
  let st' := pass st c
  if st'.vars.map (·.lab) == st.vars.map (·.lab) && st'.arrs.map (·.lab) == st.arrs.map (·.lab) then st else infer st' c

/-! Products of 64 bits show the upper halves of their operands, so operands that are not public are marked as short. -/
def narrow : E → Bool
  | .lit n => n < 2 ^ 32
  | .low w _ | .fit w _ => w.bits ≤ 32
  | .bin op w a b => isCmp op || ([Op.add, .mul, .shl, .wadd, .wsub, .wmul, .wshl].contains op && w.bits ≤ 32) ||
      (op == .and && (narrow a || narrow b))
  | .sel _ a b => narrow a && narrow b
  | _ => false
def short (st : State) (e : E) : E :=
  if labE st e == .pub || narrow e then e
  else if (width st e).bits ≤ 32 then .fit .u32 e
  else match e with
    | .bin .shr _ _ (.lit k) => if 32 ≤ k then .fit .u32 e else e
    | _ => e
def markE (st : State) : E → E
  | .get a i => .get a (markE st i) | .tab T w i => .tab T w (markE st i)
  | .bin op w a b =>
    let a := markE st a; let b := markE st b
    if w == .u64 && [Op.mul, .wmul, .mulhi].contains op then .bin op w (short st a) (short st b) else .bin op w a b
  | .sel c a b => .sel (markE st c) (markE st a) (markE st b)
  | .low w e => .low w (markE st e) | .fit w e => .fit w (markE st e)
  | e => e
def markSl (st : State) (x : Sl) : Sl := ⟨x.a, markE st x.off, markE st x.len⟩
def markS (st : State) : S → S
  | .seq a b => .seq (markS st a) (markS st b)
  | .set x e => .set x (markE st e) | .put a i e => .put a (markE st i) (markE st e)
  | .ite c a b => .ite (markE st c) (markS st a) (markS st b)
  | .for i lo hi b => .for i (markE st lo) (markE st hi) (markS st b)
  | .call f inf x args arrs => .call f inf x (args.map (markE st)) (arrs.map (markSl st))
  | .xof d dst ps => .xof d (markSl st dst) (ps.map (markSl st))
  | .reveal x e => .reveal x (markE st e) | .reveals d s => .reveals (markSl st d) (markSl st s)
  | .commit d s b => .commit (markSl st d) (markSl st s) b | .reply a b => .reply (markSl st a) (markSl st b)
  | s => s

/-! Terms. -/
def qn (n : Nat) : Lean.Expr := mkRawNatLit n
def qw : W → Lean.Expr | .u8 => mkConst ``W.u8 | .u16 => mkConst ``W.u16 | .u32 => mkConst ``W.u32 | .u64 => mkConst ``W.u64
def ql : Lab → Lean.Expr | .pub => mkConst ``Lab.pub | .any => mkConst ``Lab.any | .sec => mkConst ``Lab.sec
def qop (o : Op) : Lean.Expr := mkConst (``Op ++ (toString (repr o)).toName.componentsRev.head!)
def qlist (t : Name) (l : List Lean.Expr) : Lean.Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) (mkConst t) a r) (mkApp (mkConst ``List.nil [0]) (mkConst t))
def qopt : Option Nat → Lean.Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)
  | some n => mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (qn n)
def qe : E → Lean.Expr
  | .lit n => mkApp (mkConst ``Expr.lit) (qn n)
  | .var x => mkApp (mkConst ``Expr.var) (qn x)
  | .len a => mkApp (mkConst ``Expr.len) (qn a)
  | .get a i => mkApp2 (mkConst ``Expr.get) (qn a) (qe i)
  | .tab T _ i => mkApp2 (mkConst ``Expr.tab) (mkConst T) (qe i)
  | .bin o w a b => mkApp4 (mkConst ``Expr.bin) (qop o) (qw w) (qe a) (qe b)
  | .sel c a b => mkApp3 (mkConst ``Expr.sel) (qe c) (qe a) (qe b)
  | .low w e => mkApp2 (mkConst ``Expr.low) (qw w) (qe e)
  | .fit w e => mkApp2 (mkConst ``Expr.fit) (qw w) (qe e)
def qsl (x : Sl) : Lean.Expr := mkApp3 (mkConst ``Slice.mk) (qn x.a) (qe x.off) (qe x.len)
def qs : S → Lean.Expr
  | .skip => mkConst ``Stmt.skip
  | .seq a b => mkApp2 (mkConst ``Stmt.seq) (qs a) (qs b)
  | .set x e => mkApp2 (mkConst ``Stmt.set) (qn x) (qe e)
  | .put a i e => mkApp3 (mkConst ``Stmt.put) (qn a) (qe i) (qe e)
  | .ite c a b => mkApp3 (mkConst ``Stmt.ite) (qe c) (qs a) (qs b)
  | .for i lo hi b => mkApp4 (mkConst ``Stmt.for) (qn i) (qe lo) (qe hi) (qs b)
  | .call f _ x args arrs => mkApp6 (mkConst ``Stmt.call) (mkApp (mkConst ``Proc.head) (mkConst f))
      (mkApp (mkConst ``Proc.body) (mkConst f)) (mkApp (mkConst ``Proc.res) (mkConst f)) (qopt x)
      (qlist ``Threshold.Lang.Expr (args.map qe)) (qlist ``Slice (arrs.map qsl))
  | .xof d dst ps => mkApp3 (mkConst ``Stmt.xof) (mkConst d) (qsl dst) (qlist ``Slice (ps.map qsl))
  | .reveal x e => mkApp2 (mkConst ``Stmt.reveal) (qn x) (qe e)
  | .reveals d s => mkApp2 (mkConst ``Stmt.reveals) (qsl d) (qsl s)
  | .commit a n b => mkApp3 (mkConst ``Stmt.commit) (qsl a) (qsl n) (qn b)
  | .reply a b => mkApp2 (mkConst ``Stmt.reply) (qsl a) (qsl b)
  | .stop => mkConst ``Stmt.stop
def qvar (v : VarI) : Lean.Expr := mkApp3 (mkConst ``Var.mk) (mkStrLit v.name) (qw v.w) (ql v.lab)
def qarr (out : Bool) (a : ArrI) : Lean.Expr :=
  mkApp5 (mkConst ``Arr.mk) (mkStrLit a.name) (qw a.w) (ql a.lab) (qopt a.size) (toExpr (out && a.out))

def sizeOfArr (s : Syntax) : M Nat := do
  let .lit n ← at_ [] s .u64 | throwErrorAt s "the size of an array is a constant"
  return n

def elabProc (stx : Syntax) : M (Lean.Expr × Info) := do
  let mut Γ : Scope := []; let mut order := #[]
  for p in stx[3].getArgs do
    let (o, l, w) ← typeOf p[3].getArgs
    for id in p[1].getArgs do
      let name ← plain id
      if (← fresh name) != name then throwErrorAt id "this name is taken"
      if p[4].isNone then
        if o then throwErrorAt p "only arrays are mut"
        Γ := (id.getId, ← newVar name w (some (l.getD .any))) :: Γ
        order := order.push false
      else
        let size ← if p[4][1].isNone then pure none else some <$> sizeOfArr p[4][1][0]
        modify fun st => { st with arrs := st.arrs.push ⟨name, w, l.getD .any, size, o, true⟩, arrNames := st.arrNames.push id.getId }
        order := order.push true
  let nargs := (← get).vars.size; let npar := (← get).arrs.size
  let ss := stx[5][1].getArgs.toList
  let locs := ss.takeWhile (·.getKind == ``sLocal); let ss := ss.drop locs.length
  for s in locs do
    let (_, l, w) ← typeOf s[3].getArgs
    let name ← plain s[1]
    if (← fresh name) != name then throwErrorAt s[1] "this name is taken"
    let n ← sizeOfArr s[5]
    modify fun st => { st with arrs := st.arrs.push ⟨name, w, l.getD .pub, some n, true, l.isSome⟩, arrNames := st.arrNames.push s[1].getId }
  let resW ← if stx[4].isNone then pure none else do
    let some w := wOfName? stx[4][1].getId | throwErrorAt stx[4][1] "expected u8, u16, u32 or u64"
    pure (some w)
  let mut cs := #[]; let mut res := E.lit 0; let mut seen := false
  for s in ss do
    if seen then throwErrorAt s "return is the last statement of the procedure"
    if s.getKind == ``sReturn then
      let some w := resW | throwErrorAt s "this procedure declares no result"
      res ← at_ Γ s[1] w; seen := true
      cs := cs ++ (← takePre).toArray
    else
      let (Γ', c) ← stmt Γ s
      Γ := Γ'; cs := (cs ++ (← takePre).toArray).push c
  if resW.isSome && !seen then throwErrorAt stx[4] "return is missing"
  let body := seqs cs.toList
  let st := infer (← get) body
  let body := markS st body
  res := markE st res
  let head := mkApp5 (mkConst ``Head.mk) (mkStrLit (← plain stx[2])) (qn nargs) (qlist ``Var (st.vars.toList.map qvar))
    (qlist ``Arr ((st.arrs.toList.take npar).map (qarr true))) (qlist ``Arr ((st.arrs.toList.drop npar).map (qarr false)))
  return (mkApp3 (mkConst ``Proc.mk) head (qs body) (qe res),
    ⟨order.toList, st.vars.toList.take nargs, st.arrs.toList.take npar, resW, labE st res⟩)

@[command_elab cProc] def elabProcCmd : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[2].getId
  liftTermElabM <| withoutErrToSorry do
    let ((v, inf), _) ← (elabProc stx).run {}
    let d := Declaration.defnDecl
      { name, levelParams := [], type := mkConst ``Proc, value := v, safety := .safe, hints := .regular (getMaxHeight (← getEnv) v + 1) }
    addDecl d
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) (compileDecl d)
    modifyEnv (infoExt.insert · name inf)
    addDeclarationRangesFromSyntax name stx stx[2]
    addTermInfo' stx[2] (mkConst name) (isBinder := true)
    if let some d := stx[0].getOptional? then addDocStringCore name (TSyntax.getDocString ⟨d⟩)

end Threshold.Lang.Notation
