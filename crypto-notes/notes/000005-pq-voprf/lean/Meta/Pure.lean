import Meta.Labels
/-! Untrusted. Relations between the values of terms without effects in two runs. -/
open Lean Meta Aeneas.Std

namespace Sylvanite.Leak.Check
open Instrument

/-- For a term of the first run: its twin, its label and the proof. -/
abbrev Env := Std.HashMap Expr (Expr × Lab × Expr)
abbrev M := ReaderT Env MetaM

def lemmas (ns : Name) (n : Name) : MetaM (Array Name) := do
  let b := `Sylvanite.Leak ++ ns ++ n.replacePrefix `Aeneas.Std .anonymous
  let env ← getEnv
  return (#[b] ++ #[`usize, `range, `rangeTo, `rangeFrom, `slice, `vec].map (b ++ ·)).filter env.contains

/-- The type of a mutable borrow. -/
def borrow (α : Expr) : Bool := α.isAppOfArity ``Prod 2 && α.appArg!.isForall

/-- A projection, as the structure and the field number. -/
def proj? (e : Expr) : MetaM (Option (Expr × Nat)) := do
  if let .proj _ i s := e then return some (s, i)
  let .const n _ := e.getAppFn | return none
  let some p ← getProjectionFnInfo? n | return none
  if p.fromClass || e.getAppNumArgs != p.numParams + 1 then return none
  return some (e.appArg!, p.i)

def ctor? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
  let .const n _ := e.getAppFn | return none
  let some (.ctorInfo c) := (← getEnv).find? n | return none
  if e.getAppNumArgs != c.numParams + c.numFields then return none
  return some (c, e.getAppArgs[c.numParams:])

/-- Opens a lemma with metavariables. Returns them with their names, and the conclusion. -/
def openLemma (n : Name) : MetaM (Array (Name × Expr) × Expr) := do
  let mut ty := (← getConstInfo n).type
  let mut xs := #[]
  while ty.isForall do
    let m ← mkFreshExprMVar ty.bindingDomain!
    xs := xs.push (ty.bindingName!, m)
    ty := ty.bindingBody!.instantiate1 m
  return (xs, ty)

mutual
/-- Pairs of subterms in which a and b differ, each with a proof of equality. -/
partial def diff (a b : Expr) : ExceptT Expr (StateT (Array (Expr × Expr × Expr)) M) Unit := do
  if a == b then return
  if (← get).any (fun x => x.1 == a && x.2.1 == b) then return
  let atom ← do
    if a.isFVar || (← read).contains a || a.getAppFn.isFVar || (← proj? a).isSome then pure true
    else if let .const n _ := a.getAppFn then pure !(← lemmas `PR n).isEmpty else pure false
  if atom then
    let (l, h) ← pureRel a b
    let ty ← inferType a
    unless l == .bot || (← norm ty l) == .pub do throwThe Expr a
    modify (·.push (a, b, ← mkExpectedTypeHint (← coerce ty l .pub a b h) (← mkEq a b)))
  else if a.isMData then diff a.mdataExpr! b.consumeMData
  else if a.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
    let info ← getFunInfoNArgs a.getAppFn a.getAppNumArgs
    for x in a.getAppArgs, y in b.getAppArgs, p in info.paramInfo do
      if x == y || p.isInstImplicit then continue
      if ← isProof x then continue
      diff x y
  else throwThe Expr a

/-- A proof of a = b, or the secret subterm. -/
partial def eqOf (a b : Expr) : M (Except Expr Expr) := do
  if a == b then return .ok (← mkEqRefl a)
  let (r, ps) ← (diff a b).run.run #[]
  if let .error e := r then return .error e
  withVars (← ps.mapM (inferType ·.1)) fun zs => do
    let a' := a.replace fun x => (ps.findIdx? (·.1 == x)).map (zs[·]!)
    let F ← mkLambdaFVars zs a'
    unless F.beta (ps.map (·.2.1)) == b || (← isDefEq (F.beta (ps.map (·.2.1))) b) do
      throwError "eqOf: {a} and {b}"
    return .ok (← mkExpectedTypeHint (← congrN F (ps.map (·.2.2))) (← mkEq a b))

partial def needEq (what : String) (a b : Expr) : M Expr := do
  match ← eqOf a b with
  | .ok h => return h
  | .error e => throwError "LEAK: {what} {a} depends on the secret {e}"

/-- Proves the hypotheses of an opened lemma; returns the label of the hole. -/
partial def discharge (xs : Array (Name × Expr)) (clone : Expr → Lab → Expr → M Expr) : M Lab := do
  let R := (xs.find? (·.1 == `R)).map (·.2)
  let α ← match R with
    | some R => do pure (← whnfCore (← whnfR (← instantiateMVars (← inferType R)))).bindingDomain!
    | none => pure default
  let mut hs := #[]
  let mut hl := Lab.bot
  let mut cl := none
  for (_, m) in xs do
    if (← m.mvarId!.isAssigned) || some m == R then continue
    let ty ← instantiateMVars (← inferType m)
    if ty.isForall then cl := some m; continue
    let x := ty.appFn!.appArg!; let y := ty.appArg!
    let pat ← parse R ty.appFn!.appFn!
    let (l, h) ← pureRel x y
    let t ← inferType x
    if R.isSome then hl ← join α hl (← holes α t pat l)
    hs := hs.push (m, t, pat, l, x, y, h)
  if let some R := R then
    hl ← norm α hl
    R.mvarId!.assign (← rel α hl)
  for (m, t, pat, l, x, y, h) in hs do
    try m.mvarId!.assign (← coerce t l (hl.fill pat) x y h)
    catch ex => throwError "LEAK: operand {x}: {ex.toMessageData}"
  if let some m := cl then m.mvarId!.assign (← clone α hl (← instantiateMVars (← inferType m)))
  return hl

partial def pureRel (a b : Expr) : M (Lab × Expr) := do
  if a == b && !a.isAppOf ``alloc.vec.Vec.deref_mut && !a.isAppOf ``Aeneas.Std.Array.to_slice_mut then
    return (.pub, ← mkEqRefl a)
  if let some (b', l, h) := (← read)[a]? then
    if b == b' then return (l, h)
  if a.isMData then return ← pureRel a.mdataExpr! b.consumeMData
  if a.isLet && b.isLet then
    return ← pureRel (a.letBody!.instantiate1 a.letValue!) (b.letBody!.instantiate1 b.letValue!)
  if a.isAppOf ``core.mem.replace && b.isAppOf ``core.mem.replace then
    return ← pureRel (← unfoldDefinition a) (← unfoldDefinition b)
  if a.isFVar then return (.top, mkConst ``True.intro)
  let ty ← inferType a
  if let (some (s, i), some (s', _)) := (← proj? a, ← proj? b) then
    if let (some (_, xs), some (_, ys)) := (← ctor? s, ← ctor? s') then return ← pureRel xs[i]! ys[i]!
    let (l, h) ← pureRel s s'
    let sty ← inferType s
    match l with
    | .pub =>
      let f ← withLocalDeclD `z sty fun z => mkLambdaFVars #[z] (if a.isProj then a.updateProj! z else mkApp a.appFn! z)
      return (.pub, ← mkCongrArg f (← mkExpectedTypeHint h (← mkEq s s')))
    | .top => return (.top, h)
    | .bot => return (.bot, h)
    | .data cs => return ((cs[0]!)[i]!, conjGet (← comps sty cs 0 (← fields sty s) (← fields sty s')) i h)
    | _ => throwError "projection {a}"
  if let (some (c, xs), some (c', ys), .ind _ _ _ ts _) := (← ctor? a, ← ctor? b, ← shape ty) then
    unless c.name == c'.name do throwError "constructors {a} {b}"
    let rs ← (xs.zip ys).mapM fun (x, y) => pureRel x y
    let cs := ts.toList.mapIdx fun i t => if i == c.cidx then rs.toList.map (·.1) else t.2.toList.map fun _ => Lab.bot
    return (.data cs, conjMk (← comps ty cs c.cidx xs ys) (rs.map (·.2)))
  if a.isApp && (a.appFn!.isFVar || (← proj? a.appFn!).isSome) then
    let (.back F G α l, h) ← pureRel a.appFn! b.appFn! | do
      if ← flat ty then return (.top, mkConst ``True.intro) else throwError "borrow {a}"
    let y := a.appArg!; let y' := b.appArg!
    let (ly, hy) ← pureRel y y'
    let yt ← inferType y
    let (pF, pG) ← withLocalDeclD `S (← mkArrow α (← mkArrow α (mkSort 0))) fun S =>
      return (← parse S (mkApp F S), ← parse S (mkApp G S))
    let S ← norm α (← join α l (← holes α yt pF ly))
    return (S.fill pG, mkAppN h #[← rel α S, ← le α l S, y, y', ← coerce yt ly (S.fill pF) y y' hy])
  if let .const n _ := a.getAppFn then
    for lem in ← lemmas `PR n do
      let (xs, c) ← openLemma lem
      if ← withReducible (isDefEq c.appFn!.appArg! a <&&> isDefEq c.appArg! b) then
        let pat ← parse ((xs.find? (·.1 == `R)).map (·.2)) (← instantiateMVars c.appFn!.appFn!)
        let hl ← discharge xs fun _ _ _ => throwError "clone"
        return (hl.fill pat, ← instantiateMVars (mkAppN (mkConst lem) (xs.map (·.2))))
  match ← eqOf a b with
  | .ok h => return (.pub, h)
  | .error e =>
    if a.isAppOfArity ``Aeneas.Std.Array.make 4 && b.isAppOfArity ``Aeneas.Std.Array.make 4 && !(← flat ty) then
      let #[α, n, l, h] := a.getAppArgs | unreachable!
      let #[_, _, l', h'] := b.getAppArgs | unreachable!
      if let (some (_, xs), some (_, ys)) := (l.listLit?, l'.listLit?) then
        let rs ← (xs.zip ys).mapM fun (x, y) => pureRel x y
        let S ← norm α (← rs.foldlM (fun s r => join α s r.1) .bot)
        let R ← rel α S
        let mut p := mkApp3 (mkConst ``List.Forall₂.nil [0, 0]) α α R
        let mut t := mkApp (mkConst ``List.nil [0]) α; let mut t' := t
        for ((x, y), r) in ((xs.zip ys).zip rs).reverse do
          p := mkAppN (mkConst ``List.Forall₂.cons [0, 0]) #[α, α, R, x, y, t, t', ← coerce α r.1 S x y r.2, p]
          t := mkApp3 (mkConst ``List.cons [0]) α x t; t' := mkApp3 (mkConst ``List.cons [0]) α y t'
        return (.seq S, mkAppN (mkConst ``make_rel) #[α, R, n, l, l', h, h', p])
    if ← flat ty then return (.top, mkConst ``True.intro) else throwError "no rule for {a} (secret {e})"
end

/-- Records that x and y are related at label l, with what follows for the values that contain them. -/
partial def learn (x y : Expr) (l : Lab) (h : Expr) : M Env := do
  let env := (← read).insert x (y, l, h)
  let fun' (e : Env) (k : M Env) : M Env := fun _ => k e
  if l == .pub then
    for (f, inj) in [(``alloc.vec.Vec.deref, ``deref_inj), (``Aeneas.Std.Array.to_slice, ``to_slice_inj)] do
      if x.isAppOf f && y.isAppOf f then
        let h ← mkAppM inj #[← mkExpectedTypeHint h (← mkEq x y)]
        return ← fun' env (learn x.appArg! y.appArg! .pub h)
  if let (some (s, i), some (s', _)) := (← proj? x, ← proj? y) then
    let sty ← inferType s
    let (ls, hs) ← pureRel s s'
    if let .data [c] ← expand sty ls then
      if ls != .pub && ls != .bot then
        let xs ← fields sty s; let ys ← fields sty s'
        let old ← comps sty [c] 0 xs ys
        let hs ← coerce sty ls (.data [c]) s s' hs
        let c' := c.set i l
        let ps := xs.mapIdx fun j _ => if j == i then h else conjGet old j hs
        return ← fun' env (learn s s' (.data [c']) (conjMk (← comps sty [c'] 0 xs ys) ps))
  return env

end Sylvanite.Leak.Check
