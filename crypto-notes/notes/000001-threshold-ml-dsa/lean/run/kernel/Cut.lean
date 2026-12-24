import Print
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Transcript
open Lean Meta Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel

/-! Runs a circuit, cuts the run into pieces and writes for each piece a theorem that the kernel tests. It is no part of the proof: a wrong value fails its piece. -/
namespace Cut

structure Cfg where
  ns : Name
  B : Nat × Nat
  thr : Nat
  ren : List (Name × String)
  always : List Name
  /-- Programs with no transcript that stay one piece. -/
  whole : List Name := []
  file : String

structure St where
  n : Nat := 0
  insts : Std.HashMap Expr (Expr × Bool) := {}
  vals : Std.HashMap Expr Expr := {}
  lits : Std.HashMap Expr (Option (Expr × String)) := {}

abbrev G := ReaderT Cfg (StateRefT St MetaM)

def short (c : Cfg) (n : Name) : String :=
  match c.ren.lookup n with
  | some s => s
  | none =>
    if c.ns.isPrefixOf n then (n.replacePrefix c.ns .anonymous).toString
    else if n.getPrefix == `Aggregate.Iop.Fidelity.Kernel && n.isStr then n.getString!
    else if n == ``Q || n == ``M || n == ``Lc || n == ``Sh then n.getString!
    else if n == ``Bool.true then "true" else if n == ``Bool.false then "false"
    else if (`Aggregate.Iop.Fidelity).isPrefixOf n && n.components.length > 4 && [`Top, `Paths, `Transcript, `Opening, `Rows, `Tree, `BoolHalf, `Fold, `All, `Pins, `Fast].contains (n.components.getD 3 .anonymous) then (n.replacePrefix `Aggregate.Iop.Fidelity .anonymous).toString
    else if (`Aggregate.Iop.Fidelity).isPrefixOf n then n.toString
    else if [`List, `Nat, `Option, `Unit, `Prod, `Bool, `Min, `Max].contains n.getRoot then n.toString else "_root_." ++ n.toString

partial def lvl : Level → String
  | l => match l.toNat with | some k => toString k | none => "_"

def opOf (n : Name) : Option String :=
  [(``HAdd.hAdd, "+"), (``HMul.hMul, "*"), (``HSub.hSub, "-"), (``HDiv.hDiv, "/"), (``HMod.hMod, "%"), (``HPow.hPow, "^")].lookup n
def holes : List (Name × Nat) := [(``List.take, 1), (``List.drop, 1), (``List.length, 1), (``List.getD, 1), (``List.reverse, 1),
  (``List.append, 1), (``List.flatten, 1), (``List.zip, 2), (``List.zipIdx, 1), (``List.dropLast, 1), (``List.getLastD, 1),
  (``List.tail, 1), (``Min.min, 2), (``Lit.put, 1), (``seq, 3), (``turns, 3), (``seqT, 3), (``turnsT, 3), (``lift, 2)]

partial def pp (c : Cfg) (e : Expr) (bs : List String := []) : String :=
  if e == nil tL then "E" else if e == tQ then "Q" else if e == mkApp (mkConst ``Lc) tQ then "L" else if e == tList (mkApp (mkConst ``Lc) tQ) then "LL" else if e == tL then "L" else if e == tList tL then "LL" else if e == tN then "Nat" else
  match e with
  | .bvar i => bs.getD i "?"
  | .mdata _ b => pp c b bs
  | .lit (.natVal n) => toString n
  | .lit _ => "?"
  | .sort l => if l.toNat == some 1 then "Type" else if l.toNat == some 0 then "Prop" else s!"(Sort {lvl l})"
  | .const n us => if us.isEmpty then "@" ++ short c n else "@" ++ short c n ++ ".{" ++ ",".intercalate (us.map lvl) ++ "}"
  | .lam _ t b _ => let x := s!"x{bs.length}"; s!"(fun ({x} : {pp c t bs}) => {pp c b (x :: bs)})"
  | .forallE _ t b _ =>
    if b.hasLooseBVar 0 then let x := s!"x{bs.length}"; s!"(({x} : {pp c t bs}) → {pp c b (x :: bs)})"
    else s!"({pp c t bs} → {pp c b ("?" :: bs)})"
  | .letE _ t v b _ => let x := s!"x{bs.length}"; s!"(let {x} : {pp c t bs} := {pp c v bs}; {pp c b (x :: bs)})"
  | .proj _ i s => s!"({pp c s bs}).{i + 1}"
  | .app .. =>
    let f := e.getAppFn; let as := e.getAppArgs
    if e.isAppOfArity ``OfNat.ofNat 3 && as[0]! == tN && as[1]!.isRawNatLit then pp c as[1]! bs
    else if (e.isAppOfArity ``V 1 || e.isAppOfArity ``J 1) && as[0]!.isRawNatLit then
      let n := as[0]!.rawNatLit?.get!
      let j := f.isConstOf ``J
      if 2 ^ 60 ≤ n && n < 2 ^ 61 then s!"({if j then "JU" else "U"} {n - 2 ^ 60})" else s!"({if j then "J" else "V"} {n})"
    else if e.isAppOfArity ``repC 10 && (as[0]! == tL || as[0]! == mkApp (mkConst ``Lc) tQ) then
      "(rp " ++ " ".intercalate ((as.toList.drop 2).map fun a => (pp c a bs).replace "@true" "true" |>.replace "@false" "false") ++ ")"
    else if e.isAppOfArity ``repC 10 then
      s!"(@rep {pp c as[0]! bs} _ " ++ " ".intercalate ((as.toList.drop 2).map fun a => (pp c a bs).replace "@true" "true" |>.replace "@false" "false") ++ ")"
    else if e == nil (tProd tN tQ) then "Z"
    else if (e.isAppOfArity ``Jc 2 || e.isAppOfArity ``Kc 2 || e.isAppOfArity ``Vc 2) then s!"({f.constName!.getString!} {pp c as[0]! bs} {(pp c as[1]! bs).replace "@S0" "S0"})"
    else if as.size == 6 && as[0]! == tN && as[1]! == tN && as[2]! == tN && f.isConst && (opOf f.constName!).isSome then
      s!"(({pp c as[4]! bs} : Nat) {(opOf f.constName!).get!} ({pp c as[5]! bs} : Nat))"
    else if e.isAppOfArity ``HAppend.hAppend 6 && as[0]!.isAppOf ``List then s!"(@List.append _ ({pp c as[4]! bs}) ({pp c as[5]! bs}))".replace "@List.append _" "ap"
    else if f.isConst && ((holes.lookup f.constName!).map fun k => decide (k < as.size)) == some true then
      let k := (holes.lookup f.constName!).get!
      "(" ++ " ".intercalate (("@" ++ short c f.constName!) :: (List.replicate k "_" ++ (as.toList.drop k).map fun a => let s := pp c a bs; if s.startsWith "@" then "(" ++ s ++ ")" else s)) ++ ")"
    else if e.isAppOfArity ``Bind.bind 6 && (as[0]!.isAppOf ``M || as[0]!.isAppOf ``Transcript.T) then
      s!"(@{if as[0]!.isAppOf ``M then "bM" else "bT"} _ _ ({pp c as[4]! bs}) ({pp c as[5]! bs}))"
    else if e.isAppOfArity ``Pure.pure 4 && (as[0]!.isAppOf ``M || as[0]!.isAppOf ``Transcript.T) then
      s!"(@{if as[0]!.isAppOf ``M then "pM" else "pT"} {pp c as[2]! bs} ({pp c as[3]! bs}))"
    else if e.isAppOfArity ``List.cons 3 then
      let rec go (e : Expr) (acc : Array String) : Array String × Expr :=
        if e.isAppOfArity ``List.cons 3 then pp.go e.appArg! (acc.push (pp c e.appFn!.appArg! bs)) else (acc, e)
      let (xs, r) := pp.go e #[]
      if r.isAppOfArity ``List.nil 1 then "[" ++ ", ".intercalate xs.toList ++ "]"
      else "(" ++ " :: ".intercalate xs.toList ++ " :: " ++ pp c r bs ++ ")"
    else if e.isAppOfArity ``List.nil 1 then s!"([] : List {pp c as[0]! bs})"
    else if e.isAppOfArity ``List 1 then s!"(List {pp c as[0]! bs})"
    else if e.isAppOfArity ``Prod 2 then s!"({pp c as[0]! bs} × {pp c as[1]! bs})"
    else if e.isAppOfArity ``Prod.mk 4 then s!"({pp c as[2]! bs}, {pp c as[3]! bs})"
    else if e.isAppOfArity ``Prod.fst 3 then s!"({pp c as[2]! bs}).1"
    else if e.isAppOfArity ``Prod.snd 3 then s!"({pp c as[2]! bs}).2"
    else "(" ++ " ".intercalate (pp c f bs :: as.toList.map fun a => let s := pp c a bs; if s.startsWith "@" then (if a.isConst && a.constLevels!.isEmpty && !s.contains '.' then (s.drop 1).toString else "(" ++ s ++ ")") else s) ++ ")"
  | _ => "?"

def P (e : Expr) : G String := return pp (← read) e
def emit (kind : String) (ent hb : Nat) (text : String) : G Unit := do
  let h ← IO.FS.Handle.mk (← read).file .append
  h.putStrLn (Json.compress (Json.mkObj [("k", kind), ("e", ent), ("h", hb), ("t", text)]))
def fresh (p : String) : G Name := do
  let n ← modifyGet fun s => (s.n, { s with n := s.n + 1 })
  return (← read).ns ++ Name.mkSimple s!"{p}{n}"
def nm (n : Name) : String := n.getString!

def define (p : String) (ty twin : Expr) (text : String) (compile := true) (red := false) : G Expr := do
  let n ← fresh p
  let d := Declaration.defnDecl { name := n, levelParams := [], type := ty, value := twin, hints := .regular 5000, safety := .safe }
  if compile then addAndCompile d else addDecl d
  emit "def" 0 0 s!"{if red then "@[reducible] " else ""}def {nm n} : {← P ty} := {text}"
  return mkConst n

unsafe def evalU (α) [Inhabited α] (ty e : Expr) : MetaM α := evalExpr α ty e .unsafe
@[implemented_by evalU] def ev (α) [Inhabited α] (_ _ : Expr) : MetaM α := pure default
def tOut := mkApp (mkConst ``MetaM) (mkConst ``Out)
def evOut (e : Expr) : MetaM Out := do let m ← ev (MetaM Out) tOut e; m
def evOuts (e : Expr) : MetaM (Array Out) := do
  let m ← ev (MetaM (Array Out)) (mkApp (mkConst ``MetaM) (mkApp (mkConst ``Array [0]) (mkConst ``Out))) e; m
def thunk (e : Expr) := mkLambda `u .default (mkConst ``Unit) e
def tSh := mkApp (mkConst ``Sh) tQ
def tTr := mkApp (mkConst ``Tr) tQ

def canon (ty : Expr) : MetaM Expr := do
  let t ← Meta.transform (← instantiateMVars ty) (pre := fun e => do
    if e.isAppOf ``Lc || e.isAppOf ``Tree.Pt || e.isAppOf ``Claim || e.isAppOf ``Top.Both then return .visit (← whnfR e).headBeta
    else if e.isConstOf ``PUnit then return .done (mkConst ``Unit) else return .continue)
  return t

def litOf (ty : Expr) : G (Expr × Bool) := do
  if let some r := (← get).insts[ty]? then return r
  let pure' := (← synthInstance? (mkApp (mkConst ``Eqb) ty)).isSome
  let cls := mkApp (mkConst ``Lit) ty
  let i ← synthInstance cls
  let d ← define "I" cls i (← P i) (compile := false) (red := true)
  modify fun s => { s with insts := s.insts.insert ty (d, pure') }
  return (d, pure')
def prFn (ty : Expr) (used : Bool) : MetaM Expr := do
  if used then return mkApp2 (mkConst ``prOf) ty (← synthInstance (mkApp (mkConst ``Pr) ty)) else return mkApp (mkConst ``prNo) ty
def bE : G Expr := do let b := (← read).B; return pair tN tN (num b.1) (num b.2)

def atom (e : Expr) : Bool := e.isConst || e.isRawNatLit || e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``Unit.unit 0

def value (ty : Expr) (used : Bool) (self l : Expr) : G (Expr × Expr × Expr) := do
  if !used then
    let v ← define "u" ty self (← P self) (compile := false)
    return (mkApp (mkConst ``ghost) ty, v, v)
  let (I, pure') ← litOf ty
  if pure' then
    if atom l then return (I, l, l)
    if let some v := (← get).vals[l]? then return (I, v, v)
    let v ← define "v" ty l (← P l)
    modify fun s => { s with vals := s.vals.insert l v }
    return (I, v, v)
  let l ← if l.isAppOfArity ``Tr.mk 12 && !atom l.appArg! && !l.appArg!.isAppOf ``List.nil then do
      let g := l.appArg!
      let s ← match (← get).vals[g]? with
        | some s => pure s
        | none => do
          let s ← define "s" (tList (tList (tList tL))) g (← P g)
          modify fun x => { x with vals := x.vals.insert g s }
          pure s
      pure (mkApp l.appFn! s) else pure l
  let l' ← define "l" ty l (← P l)
  let v ← define "v" ty l' (← P (mkApp4 (mkConst ``Lit.put) ty I self l'))
  return (I, l', v)

def state (s : Expr) : G Expr := do
  if let some v := (← get).vals[s]? then return v
  let v ← define "c" tSh s (← P s)
  modify fun x => { x with vals := x.vals.insert s v }
  return v

structure R where
  thm : String
  (val tr st : Expr)
  (ent hb : Nat := 0)
deriving Inhabited

def fst (a b e : Expr) := mkApp3 (mkConst ``Prod.fst [0, 0]) a b e
def snd (a b e : Expr) := mkApp3 (mkConst ``Prod.snd [0, 0]) a b e
def stmt (e : Expr) (t : Option Expr) (c : Expr) (r : R) : G String := do
  match t with
  | none => return s!"Ev {← P e} {← P c} {← P r.val} {← P r.st}"
  | some t => return s!"Ev ({← P e} {← P t}) {← P c} ({← P r.val}, {← P r.tr}) {← P r.st}"
def tyOf (α : Expr) (t : Option Expr) := mkApp2 (mkConst (if t.isSome then ``Transcript.T else ``M)) tQ α

def tested (e α : Expr) (t : Option Expr) (c : Expr) (used : Bool) (o : Out) : G R := do
  let p ← define "p" (tyOf α t) e (← P e) (compile := false)
  let st ← state o.st
  let n ← fresh "t"
  match t with
  | none =>
    let (I, l, v) ← value α used (fst α tSh (mkApp p c)) o.val
    let r : R := ⟨nm n, v, default, st, o.ent, o.hb⟩
    emit "piece" o.ent o.hb s!"theorem {nm n} : {← stmt p t c r} :=\n  piece {← P I} {← P p} {← P c} {← P l} (by decide +kernel)"
    return r
  | some t0 =>
    let x := fst (tProd α tTr) tSh (mkApp2 p t0 c)
    let (I, l, v) ← value α used (fst α tTr x) o.val
    let (_, lt, t1) ← value tTr true (snd α tTr x) o.tr
    let r : R := ⟨nm n, v, t1, st, o.ent, o.hb⟩
    emit "piece" o.ent o.hb s!"theorem {nm n} : {← stmt p t c r} :=\n  pieceT {← P I} {← P p} {← P t0} {← P c} {← P l} {← P lt} (by decide +kernel)"
    return r

def cheap : List Name := [``Prod.fst, ``Prod.snd, ``List.range, ``List.range', ``List.nil, ``V, ``J, ``Prod.mk, ``List.cons, ``Option.some, ``Option.none]
partial def simple (e : Expr) : MetaM Bool := do
  if atom e || e.isSort then return true
  if let .proj _ _ s := e then return ← simple s
  let .const n _ := e.getAppFn | return false
  if cheap.contains n || (← isProjectionFn n) || (← getConstInfo n).isCtor then
    e.getAppArgs.allM fun a => do if ← isType a then pure true else simple a
  else return false

def literal (a : Expr) (force : Bool) : G (Option (Expr × String)) := do
  if let some r := (← get).lits[a]? then return r
  let r ← (do
    if ← simple a then return none
    let ty ← canon (← inferType a)
    if (← isProp ty) || ty.isSort then return none
    let some pr ← synthInstance? (mkApp (mkConst ``Pr) ty) | return none
    let some _ ← synthInstance? (mkApp (mkConst ``Lit) ty) | return none
    let cfg ← read
    let thr := if force && ty == tN then 0 else cfg.thr
    let o ← evOut (mkApp4 (mkConst ``runV) ty pr (num thr) (thunk a))
    if !o.big then return none
    let (I, l, v) ← value ty true a o.val
    let n ← fresh "e"
    emit "piece" 0 o.hb s!"theorem {nm n} : {← P a} = {← P v} :=\n  litEq {← P I} _ {← P l} (by decide +kernel)"
    return some (v, nm n))
  modify fun s => { s with lits := s.lits.insert a r }
  return r

partial def inner (e : Expr) : G (Array (Expr × Expr × String)) := do
  if !e.hasLooseBVars then
    if (← isType e) || (← isProof e) then return #[]
    if let some (v, n) ← literal e false then return #[(e, v, n)]
  match e with
  | .app .. => let mut r := #[]; for a in e.getAppArgs do r := r ++ (← inner a)
               return r
  | .lam _ _ b _ => inner b
  | .letE _ _ v b _ => return (← inner v) ++ (← inner b)
  | .mdata _ b => inner b
  | .proj _ _ b => inner b
  | _ => return #[]

def swap (e : Expr) (ls : Array (Expr × Expr × String)) : Expr × Array String := Id.run do
  let mut e := e; let mut out := #[]; let mut seen : Array Expr := #[]
  for (a, v, n) in ls do
    if !seen.contains a then
      seen := seen.push a
      e := e.replace fun x => if x == a then some v else none
      out := out.push s!"rewrite [{n}]"
  return (e, out)

def resultTy (e : Expr) (t : Option Expr) : MetaM Expr := do
  let ty ← inferType e
  let α ← mkFreshExprMVar (mkSort 1)
  unless ← isDefEq ty (tyOf α t) do throwError "not a program: {e} : {ty}"
  canon α

mutual
partial def piece (e : Expr) (t : Option Expr) (c : Expr) (used : Bool) : G R := do
  let e ← Core.betaReduce (← instantiateMVars e)
  let α ← resultTy e t
  let used := used || α.isConstOf ``Unit
  let cfg ← read
  let always := (e.find? fun x => x.isConst && cfg.always.contains x.constName!).isSome
  let B ← if cfg.whole.any e.isAppOf then pure (pair tN tN (num (10 ^ 12)) (num (10 ^ 12))) else bE
  let o ← if always then pure { (default : Out) with big := true, ent := 10 ^ 12 } else match t with
    | none => evOut (mkApp4 (mkConst ``runM) α (← prFn α used) B (thunk (mkApp e c)))
    | some t0 => evOut (mkApp4 (mkConst ``runT) α (← prFn α used) (← bE) (thunk (mkApp2 e t0 c)))
  if !o.big then return ← tested e α t c used o
  IO.eprintln s!"node {e.getAppFn} {o.ent} {o.hb}"
  let (ls, r) ← chain e t c used true (o.ent, o.hb)
  let n ← fresh "n"
  emit "node" 0 0 (s!"theorem {nm n} : {← stmt e t c r} := by\n  " ++ "\n  ".intercalate ls.toList)
  return { r with thm := nm n, ent := if always then 0 else o.ent, hb := o.hb }

partial def chain (e : Expr) (t : Option Expr) (c : Expr) (used top : Bool) (rem : Nat × Nat) : G (Array String × R) := do
  let e := e.headBeta.consumeMData
  let T := if t.isSome then "T" else "M"
  let T' := if t.isSome then "T" else ""
  if let .letE _ _ v b _ := e then return ← chain (b.instantiate1 v) t c used top rem
  let as := e.getAppArgs
  let isT ← if t.isNone && e.isApp then isDefEq (← inferType e.appArg!) tTr <&&>
      (do let ty ← inferType e.appFn!; pure (ty.isAppOf ``Transcript.T || ty.isAppOf ``StateT)) else pure false
  if isT then
    let r ← piece e.appFn! (some e.appArg!) c used
    let α ← resultTy e.appFn! (some e.appArg!)
    return (#[s!"exact {r.thm}"], { r with val := pair α tTr r.val r.tr })
  if e.isAppOfArity ``Pure.pure 4 then
    if ← simple as[3]! then return (#[s!"exact Ev.pure{T}"], { thm := "", val := as[3]!, tr := t.getD default, st := c })
  if !top && !e.isAppOfArity ``Bind.bind 6 then
    let r ← piece e t c used
    return (#[s!"exact {r.thm}"], r)
  if e.isAppOfArity ``Bind.bind 6 then
    let tail := match as[5]! with | .lam _ _ b _ => b.isAppOfArity ``Pure.pure 4 && as[4]!.isAppOf `Aggregate.Iop.Fidelity.Fast.flush | _ => false
    if !top && !tail && !over (← read).B rem.1 rem.2 then
      let α ← resultTy e t
      let u := used || α.isConstOf ``Unit
      let o ← match t with
        | none => evOut (mkApp4 (mkConst ``runM) α (← prFn α u) (← bE) (thunk (mkApp e c)))
        | some t0 => evOut (mkApp4 (mkConst ``runT) α (← prFn α u) (← bE) (thunk (mkApp2 e t0 c)))
      if !o.big then
        let r ← tested (← Core.betaReduce e) α t c u o
        return (#[s!"exact {r.thm}"], r)
    let f := as[5]!
    let u := match f with | .lam _ _ b _ => b.hasLooseBVar 0 | _ => true
    let r ← piece as[4]! t c u
    let (ls, r') ← chain (mkApp f r.val) (t.map fun _ => r.tr) r.st used false (rem.1 - r.ent, rem.2 - r.hb)
    return (#[s!"refine Ev.bind{T} {r.thm} ?_"] ++ ls, r')
  if e.isAppOfArity ``lift 3 && t.isSome then
    let r ← piece as[2]! none c used
    return (#[s!"exact Ev.liftT {r.thm}"], { r with tr := t.get! })
  if e.isAppOfArity ``ite 5 then
    let b ← ev Bool (mkConst ``Bool) (mkApp2 (mkConst ``Decidable.decide) as[1]! as[2]!)
    let (ls, r) ← chain (if b then as[3]! else as[4]!) t c used true rem
    return (#[s!"refine Ev.{if b then "pos" else "neg"}{T'} (by decide +kernel) ?_"] ++ ls, r)
  if e.isAppOfArity ``seq 5 || e.isAppOfArity ``seqT 5 then return ← loop e t c used false
  if e.isAppOfArity ``turns 6 || e.isAppOfArity ``turnsT 6 then return ← loop e t c used true
  if let .reduced e' ← reduceMatcher? e then return ← chain e' t c used true rem
  let .const f us := e.getAppFn | throwError "no rule for {e}"
  if let some info ← getProjectionFnInfo? f then
    let s ← whnf as[info.numParams]!
    let e' := mkAppN s.getAppArgs[info.numParams + info.i]! (as.extract (info.numParams + 1) as.size)
    let r ← piece e' t c used
    return (#[s!"exact {r.thm}"], r)
  let mut ws := #[]
  for a in as do
    if !(← isType a) && (!f.getString!.startsWith "foldList" || (← inferType a).isConstOf ``Nat) then
      if let some (v, n) ← literal a true then ws := ws.push (a, v, n)
  let (e, pre) := swap e ws
  let as := e.getAppArgs
  let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no equation for {f}"
  let ty ← inferType (mkConst eqn us)
  let k ← forallTelescope ty fun xs _ => pure xs.size
  let insts ← forallTelescope ty fun xs _ => xs.mapM fun x => return (← x.fvarId!.getBinderInfo).isInstImplicit
  let all := as ++ t.toArray
  if k > all.size then
    let α ← resultTy e t
    let u := used || α.isConstOf ``Unit
    let big := pair tN tN (num (10 ^ 12)) (num (10 ^ 12))
    let o ← match t with
      | none => evOut (mkApp4 (mkConst ``runM) α (← prFn α u) big (thunk (mkApp e c)))
      | some t0 => evOut (mkApp4 (mkConst ``runT) α (← prFn α u) big (thunk (mkApp2 e t0 c)))
    let r ← tested e α t c u o
    return (pre ++ #[s!"exact {r.thm}"], r)
  let rhs := (← instantiateForall ty (all.extract 0 k)).appArg!
  let mut call := "@" ++ short (← read) eqn
  for i in [0:k] do call := call ++ " " ++ (← if insts[i]! then do pure s!"({← P all[i]!})" else pure "_")
  if k == as.size then
    let (ls, r) ← chain (← Core.betaReduce rhs) t c used true rem
    return (pre ++ #[s!"refine Ev.of_eq{T'} ({call}) ?_"] ++ ls, r)
  else if k == as.size + 1 then
    let α ← resultTy e t
    let (ls, r) ← chain (← Core.betaReduce rhs) none c true true rem
    let v ← whnfR r.val
    let (a, b) := if v.isAppOfArity ``Prod.mk 4 then (v.appFn!.appArg!, v.appArg!) else (fst α tTr r.val, snd α tTr r.val)
    return (pre ++ #[s!"refine Ev.of_eq ({call}) ?_"] ++ ls, { r with val := a, tr := b })
  else throwError "equation of {f} has {k} of {as.size} arguments"

partial def loop (e : Expr) (t : Option Expr) (c : Expr) (used fold : Bool) : G (Array String × R) := do
  let as := e.getAppArgs
  let mut ls ← inner as[3]!
  ls := ls ++ (← inner as[4]!)
  if fold then ls := ls ++ (← inner as[5]!)
  let (e, pre) := swap e ls
  let as := e.getAppArgs
  let ι ← canon as[1]!; let α ← canon as[2]!
  let f ← define "F" (← inferType as[3]!) as[3]! (← P as[3]!)
  let l ← if atom as[4]! then pure as[4]! else define "L" (tList ι) as[4]! (← P as[4]!)
  let used := used || fold
  let β := if fold then α else tList α
  let prI ← if (← synthInstance? (mkApp (mkConst ``Pr) ι)).isSome then prFn ι true else prFn ι false
  let fn := match fold, t.isSome with
    | false, false => ``segSeq | false, true => ``segSeqT | true, false => ``segTurns | true, true => ``segTurnsT
  let name := match fold, t.isSome with
    | false, false => "seq" | false, true => "seqT" | true, false => "turns" | true, true => "turnsT"
  let zs := if fold then #[as[5]!] else #[]
  let cfg ← read
  let always := (e.find? fun x => x.isConst && cfg.always.contains x.constName!).isSome
  let os ← if always then evOuts (mkApp3 (mkConst ``elems) ι prI l) else evOuts (mkAppN (mkConst fn) (#[ι, α, ← prFn β used, prI, ← bE, f, l] ++ zs ++ t.toArray ++ #[c]))
  let mut lines := pre.push s!"refine Ev.{name}0 ?_"
  let mut z := zs[0]?.getD default; let mut t := t; let mut c := c
  let mut vals : Array (Bool × Expr) := #[]
  let drop (i : Nat) := mkApp3 (mkConst ``List.drop [0]) ι (num i) l
  let mk (l' z : Expr) := mkAppN e.getAppFn (#[as[0]!, as[1]!, as[2]!, f, l'] ++ (if fold then #[z] else #[]))
  let mut last : R := default
  for i in [0:os.size] do
    let o := os[i]!
    if i + 1 == os.size then
      last ← if always then piece (mk (drop o.start) z) t c used else tested (mk (drop o.start) z) β t c used o
      lines := lines.push s!"exact {last.thm}"
    else if o.big then
      let (I, _) ← litOf (mkApp (mkConst ``Option [0]) ι)
      let x ← if atom o.val then pure o.val else define "x" ι o.val (← P o.val)
      let body := (← instantiateValueLevelParams (← getConstInfo f.constName!) []).beta ((if fold then #[z] else #[]) ++ #[x])
      let r ← piece body t c used
      lines := lines.push s!"refine Ev.{name}One (j := {o.start + 1}) (litEq {← P I} _ (some {← P x}) (by decide +kernel)) {r.thm} rfl ?_"
      vals := vals.push (true, r.val); z := r.val; t := t.map fun _ => r.tr; c := r.st
    else
      let r ← tested (mk (mkApp3 (mkConst ``List.take [0]) ι (num o.n) (drop o.start)) z) β t c used o
      lines := lines.push s!"refine Ev.{name}Cut (j := {o.start + o.n}) {o.n} {r.thm} rfl ?_"
      vals := vals.push (false, r.val); z := r.val; t := t.map fun _ => r.tr; c := r.st
  if fold then return (lines, last)
  let v := vals.foldr (fun x r => if x.1 then cons α x.2 r else mkApp3 (mkConst ``List.append [0]) α x.2 r) last.val
  let v ← define "w" β v (← P v) (compile := used)
  return (lines, { last with val := v })
end

def run (cfg : Cfg) (e : Expr) : MetaM Unit := do
  IO.FS.writeFile cfg.file ""
  let c0 := mkAppN (mkConst ``stt) #[nil tL, num 0, num 0, num 0, num 0, num 0, num 0]
  let (r, s) ← ((piece e none c0 true).run cfg).run {}
  IO.eprintln s!"end {r.thm} {← ppExpr (← whnf r.st)} names {s.n} value {pp cfg r.val}"

end Cut
