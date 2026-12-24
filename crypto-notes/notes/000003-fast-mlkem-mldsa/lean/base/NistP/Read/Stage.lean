import NistP.Read.ForKernel
/-!
# The parser, evaluated by the kernel in pieces

Compiled code runs first and marks where each piece ends; the kernel checks each piece.  Not trusted.
-/
namespace NistP.Read
theorem list_one {α β ε : Type} {f : α → β → Except ε (ForInStep β)} {a l b c r} (h : f a b = .ok (.yield c)) (e : each f l c = r) : each f (a :: l) b = r := by
  rw [each, h]; exact e
theorem pair_eq {α β : Type} {a x : α} {b y : β} (h : a = x) (k : b = y) : (a, b) = (x, y) := by rw [h, k]
end NistP.Read

namespace NistP.Stage
open Lean Meta Elab Isa.Kernel
open Read (Text program codes again turns turns_go turns_done range_go range_done foldSteps fold_go listSteps list_go mapOnto map_go map_one
  string_of text_go program_eq program_none out_eq list_one pair_eq)

/-- Allocations of compiled code in a piece, and turns of a loop: some kernels recurse at each turn. -/
def budget : Nat := 150000
def most : Nat := 2000
def progress (s : String) : CoreM Unit := do
  if (← IO.getEnv "READ_PROGRESS").isSome then (← IO.FS.Handle.mk "/dev/stderr" .append).putStrLn s

def isPart (c : Name) : Bool := (`_kernel).isPrefixOf c
partial def isVal (e : Expr) : MetaM Bool := do
  if e.isLit then return true
  let .const c _ := e.getAppFn | return false
  match (← getEnv).find? c with
  | some (.ctorInfo k) => pure (e.getAppNumArgs == k.numParams + k.numFields) <&&> (e.getAppArgs.extract k.numParams).allM isVal
  | _ => return e.isConst && isPart c
/-- The term holds a loop over a whole text. -/
def deep (e : Expr) : Bool := e.getUsedConstants.any
  [``Read.NistP.Edge.C.reading, ``Read.NistP.Edge.C.tokens, ``Read.NistP.Edge.C.lex, ``Read.NistP.Edge.C.unit, ``ForIn.forIn, ``Read.Range.loop, ``Read.Range.capped, ``Read.each].contains
/-- A type whose values hold no functions. -/
def plain (t : Expr) : MetaM Bool := do
  return (← isData t) && !((← whnfD t).getUsedConstants.any [``Read.NistP.Edge.C.Rec, ``Read.NistP.Edge.C.Declarator].contains) && ((← whnfD t).find? (·.isForall)).isNone

def eqOf (a b : Expr) : MetaM Expr := do let t ← inferType a; return mkApp3 (.const ``Eq [← getLevel t]) t a b
def trans (a b c h k : Expr) : MetaM Expr := do let t ← inferType a; return mkApp6 (.const ``Eq.trans [← getLevel t]) t a b c h k
/-- From `f[x] = r` and `a = x` -/
def along (f a x h r k : Expr) : MetaM Expr := do
  let (α, β) := (← inferType a, ← inferType r)
  trans (f.beta #[a]) (f.beta #[x]) r (mkApp6 (.const ``congrArg [← getLevel α, ← getLevel β]) α β a x f h) k
/-- The value, one level deep -/
partial def opened (v : Expr) : MetaM Expr := do
  let .const c _ := v | return v
  let some (.defnInfo d) := (← getEnv).find? c | return v
  opened d.value
def nat (n : Nat) := mkRawNatLit n
def app (c : Name) (a : Array Expr) := mkAppN (mkConst c) a
def cons (α a l : Expr) := mkApp3 (.const ``List.cons [0]) α a l
def pair (a b : Expr) : MetaM Expr := return mkApp4 (.const ``Prod.mk [0, 0]) (← inferType a) (← inferType b) a b
def members (l : Expr) : MetaM (Option (Expr × Expr)) := do
  let l ← opened l
  return if l.isAppOfArity ``List.cons 3 then some (l.appFn!.appArg!, l.appArg!) else none
/-- At most `k` members further, and their number -/
def further (l : Expr) (k : Nat) : MetaM (Nat × Expr) := do
  let mut l := l
  for i in [0:k] do
    let some (_, r) ← members l | return (i, l)
    l := r
  return (k, l)

def checked (a b : Expr) : M Expr := do
  let name ← freshName "step"
  let (h, t) := (← IO.getNumHeartbeats, ← IO.monoMsNow)
  withOptions (fun o => maxHeartbeats.set (maxRecDepth.set o 100000000) 0) <|
    addDecl <| .thmDecl { name, levelParams := [], type := ← eqOf a b, value := ← mkEqRefl b }
  progress s!"{name} {(Isa.Kernelize.bodyOf a).getAppFn.constName}: {(← IO.monoMsNow) - t} ms, {((← IO.getNumHeartbeats) - h) / 1000}k"
  return mkConst name
def byRfl (e v : Expr) : M Expr := do
  let (k, h) ← forKernel e
  trans e k v (← mkEqSymm h) (← checked k v)

/-- A step of unfolding, checked with variables for the arguments that it does not look at, so that the kernel cannot run on. -/
def unfolds (e : Expr) (step : Expr → MetaM Expr) (all := false) : M (Expr × Expr) := do
  let args := e.getAppArgs
  let some_ ← (Array.range args.size).filterM fun i => do
    let t ← inferType args[i]!
    return !(← isErased t) && (← isClass? t).isNone && (all || args[i]!.isLambda || deep args[i]!)
  let (a, b) ← withLocalDeclsDND (← some_.mapM fun i => return (`x, ← inferType args[i]!)) fun xs => do
    let a := mkAppN e.getAppFn ((some_.zip xs).foldl (fun l (i, x) => l.set! i x) args)
    return (← mkLambdaFVars xs a, ← mkLambdaFVars xs (← step a))
  let given := some_.map (args[·]!)
  let e' := b.beta given
  return (e', ← mkExpectedTypeHint (← given.foldlM (mkCongrFun · ·) (← checked a b)) (← eqOf e e'))

unsafe def valueOf (ty : Expr) (o : Obj) : M Expr := do
  let (v, hs) ← quoteValue ty o
  unless hs.isEmpty do throwError "a proof in a value of {ty}"
  return v
unsafe def run (e : Expr) : M Obj := do alignConsts e; evalObj (← inferType e) e
unsafe def piece (e : Expr) (o : Obj) : M (Expr × Expr) := do
  let v ← valueOf (← inferType e) o
  return (v, ← byRfl e v)

/-- The function as a definition, applied to the values in it. -/
def named (g : Expr) : M Expr := do
  unless g.isLambda do return g
  let cs := (g.getUsedConstants.filter isPart).map mkConst
  let value ← Isa.Kernelize.abstractConsts g cs
  let name ← freshName "body"
  addAndCompile <| .defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }
  return mkAppN (mkConst name) cs

/-- Turns of a loop by compiled code: their number within the budget, the state behind them, and whether the loop has been left. -/
def ahead {σ : Type} (step : Nat → σ → Option (Bool × σ)) (n : Nat) (s : σ) : M (Nat × σ × Bool) := do
  let h ← IO.getNumHeartbeats
  let mut s := s
  for j in [0:min n most] do
    let some (left, t) ← IO.lazyPure fun _ => step j s | throwError "the parser refuses the text"
    if j > 0 && (← IO.getNumHeartbeats) - h > 2 * budget then return (j, s, false)
    if left || (← IO.getNumHeartbeats) - h > budget then return (j + 1, t, left)
    s := t
  return (min n most, s, false)
def turn {β : Type} : ForInStep β → Bool × β
  | .done b => (true, b) | .yield b => (false, b)

/-- The value of a closed term, with a proof. -/
unsafe def ev (e : Expr) (argsDone := false) : M (Expr × Expr) := withIncRecDepth do
  let e := e.consumeMData.headBeta
  if ← isVal e then return (e, ← mkEqRefl e)
  let same (e' : Expr) : M (Expr × Expr) := do let (v, h) ← ev e'; return (v, ← mkExpectedTypeHint h (← eqOf e v))
  let after (step : Expr → MetaM Expr) (all := false) : M (Expr × Expr) := do
    let (e', h) ← unfolds e step all
    let (v, k) ← ev e'
    return (v, ← trans e e' v h k)
  let mut known := none
  if !deep e then
    let h ← IO.getNumHeartbeats
    let o ← run e
    if (← lastCost.get) ≤ 4 * budget then return ← piece e o
    progress s!"long {e.getAppFn} {(← IO.getNumHeartbeats) - h}"
    known := some o
  match e with
  | .letE _ t v b _ =>
    if (← plain t) && !(← isVal v) then
      let (x, h) ← ev v
      let (r, k) ← ev (b.instantiate1 x)
      return (r, ← mkExpectedTypeHint (← along (.lam `x t b .default) v x h r k) (← eqOf e r))
    same (b.instantiate1 v)
  | .proj n i s =>
    let (x, h) ← ev s
    let r := (← opened x).getAppArgs[(← getConstInfoInduct n).numParams + i]!
    return (r, ← along (.lam `x (← inferType s) (.proj n i (.bvar 0)) .default) s x h r (← mkEqRefl r))
  | _ =>
  let f := e.getAppFn
  let .const c us := f | same (← whnfCore e)
  let args := e.getAppArgs
  let env ← getEnv
  let info ← getMatcherInfo? c
  -- arguments first; of a choice only what decides it
  if !argsDone && c != ``ite then
    let mut cur := e
    let mut steps := #[]
    for i in [0:args.size] do
      if let some m := info then unless m.getFirstDiscrPos ≤ i && i < m.getFirstAltPos || i ≥ m.arity do continue
      let x := args[i]!
      if (← isVal x) || !(← plain (← inferType x)) then continue
      let (v, h) ← ev x
      let g := Expr.lam `x (← inferType x) (mkAppN f (cur.getAppArgs.set! i (.bvar 0))) .default
      steps := steps.push (g, x, v, h); cur := g.beta #[v]
    if !steps.isEmpty then
      let (r, k) ← ev cur true
      return (r, ← steps.foldrM (fun (g, x, v, h) k => along g x v h r k) k)
  let close (steps : Array (Expr → M Expr)) (r h : Expr) : M (Expr × Expr) := do
    return (r, ← mkExpectedTypeHint (← steps.foldrM (fun s k => s k) h) (← eqOf e r))
  let result (k : Expr) : MetaM Expr := return (← inferType k).appArg!
  let ok (ε x : Expr) : MetaM Expr := return mkApp3 (.const ``Except.ok [0, 0]) ε (← inferType x) x
  let step (β : Expr) (left : Bool) (b : Expr) := mkApp2 (.const (if left then ``ForInStep.done else ``ForInStep.yield) [0]) β b
  match c, args with
  | ``ite, #[_, p, d, x, y] =>
    let (b, h) ← ev (mkApp2 (mkConst ``Decidable.decide) p d)
    let yes := b.isConstOf ``true
    let (r, k) ← ev (if yes then x else y)
    let q := mkApp3 (mkConst (if yes then ``of_decide_eq_true else ``of_decide_eq_false)) p d h
    return (r, ← trans e (if yes then x else y) r (mkApp6 (.const (if yes then ``if_pos else ``if_neg) us) p d q args[0]! x y) k)
  | ``Read.Range.loop, #[β, m, _, g, n, i, b] =>
    let (ε, g) := (m.appArg!, ← named g)
    let go : Nat → Obj → Except Obj (ForInStep Obj) := unsafeCast (← run g)
    let mut (n, i, b, steps) := (n.rawNatLit?.get!, i.rawNatLit?.get!, b, #[])
    while n > 0 do
      let i' := i
      let (j, o, left) ← ahead (fun j s => (go (i' + j) s).toOption.map turn) n (← unquote b)
      let y ← valueOf β o
      let h ← byRfl (app ``Read.Range.steps #[β, ε, g, nat j, nat i, b]) (← ok ε (step β left y))
      if left then return ← close steps (← ok ε y) (app ``range_done #[β, ε, g, nat j, nat (n - j), nat i, b, y, h])
      let (n', b') := (n, b)
      steps := steps.push fun k => show M Expr from do
        return app ``range_go #[β, ε, g, nat j, nat (n' - j), nat i', nat (i' + j), b', y, ← result k, h, ← mkEqRefl (mkConst ``true), k]
      n := n - j; i := i + j; b := y
    close steps (← ok ε b) (← mkEqRefl (← ok ε b))
  | ``Read.Range.capped, #[β, _, _, z, g, n, i, b, x, s] =>
    let (ε, g, σ) := (mkConst ``Read.String, ← named g, ← inferType s)
    let go : Nat → Obj → Obj → Obj → Except Obj (ForInStep Obj × Obj) := unsafeCast (← run g)
    let input ← unquote x
    let mut (n, i, b, s, steps) := (n.rawNatLit?.get!, i.rawNatLit?.get!, b, s, #[])
    repeat
      let i' := i
      let (j, o, left) ← ahead (fun j (b, s) => (go (i' + j) b input s).toOption.map fun (r, s) => ((turn r).1, (turn r).2, s)) n (← unquote b, ← unquote s)
      let (y, t) := (← valueOf β o.1, ← valueOf σ o.2)
      let h ← byRfl (app ``turns #[β, g, x, nat j, nat i, b, s]) (← ok ε (← pair (step β left y) t))
      if left then return ← close steps (← ok ε (← pair y t)) (app ``turns_done #[β, z, g, x, nat j, nat (n - j), nat i, b, y, s, t, h])
      let (n', b', s') := (n, b, s)
      steps := steps.push fun k => show M Expr from do
        return app ``turns_go #[β, z, g, x, nat j, nat (n' - j), nat i', nat (i' + j), b', y, s', t, ← result k, h, ← mkEqRefl (mkConst ``true), k]
      n := n - j; i := i + j; b := y; s := t
    unreachable!
  | ``List.foldl, #[β, α, g, b, l] =>
    let go : Obj → Obj → Obj := unsafeCast (← run g)
    let mut (l, b, steps) := (l, b, #[])
    while (← members l).isSome do
      let (j, l') ← further l most
      let y ← valueOf β (((unsafeCast (← unquote l) : List Obj).take j).foldl go (← unquote b))
      let h ← byRfl (app ``foldSteps #[α, β, g, nat j, l, b]) (← pair l' y)
      let (l0, b0) := (l, b)
      steps := steps.push fun k => show M Expr from return app ``fold_go #[α, β, g, nat j, l0, l', b0, y, ← result k, h, k]
      l := l'; b := y
    close steps b (← mkEqRefl b)
  | _, _ =>
  if let (``Read.each, #[α, β, m, _, g, l, b]) := (c, args) then
    if m.isAppOf ``Except then
      let (ε, g0, g) := (m.appArg!, g, ← named g)
      let go : Obj → Obj → Except Obj (ForInStep Obj) := unsafeCast (← run g)
      let mut (l, b, steps) := (l, b, #[])
      repeat
        let some (a, r) ← members l | break
        let rest : Array Obj := ((unsafeCast (← unquote l) : List Obj).take most).toArray
        let (j, o, left) ← ahead (fun j s => (go rest[j]! s).toOption.map turn) rest.size (← unquote b)
        if left then throwError "a loop is left early"
        let (l0, b0) := (l, b)
        if j == 1 then      -- perhaps a long turn
          let (x, h) ← ev (g0.beta #[a, b])
          let y := (← opened (← opened x).appArg!).appArg!
          steps := steps.push fun k => show M Expr from return app ``list_one #[α, β, ε, g, a, r, b0, y, ← result k, h, k]
          l := r; b := y
        else
          let (y, l') := (← valueOf β o, (← further l j).2)
          let v ← pair l' y
          let h ← byRfl (app ``listSteps #[α, β, ε, g, nat j, l, b]) (mkApp2 (.const ``Option.some [0]) (← inferType v) v)
          steps := steps.push fun k => show M Expr from return app ``list_go #[α, β, ε, g, nat j, l0, l', b0, y, ← result k, h, k]
          l := l'; b := y
      return ← close steps (← ok ε b) (← mkEqRefl (← ok ε b))
  if info.isSome then
    return ← after fun a => do
      let .reduced r ← withTransparency .all (reduceMatcher? a) | throwError "stuck at {f}"
      return r
  if let some p := env.getProjectionFnInfo? c then
    if p.fromClass then
      if (← withTransparency .default (unfoldProjInst? e)).isSome then return ← after (all := true) fun a => return (← withTransparency .default (unfoldProjInst? a)).get!
    else if ← isVal args[p.numParams]! then
      return ← after fun a => return mkAppN (← opened args[p.numParams]!).getAppArgs[p.numParams + p.i]! (a.getAppArgs.extract (p.numParams + 1))
  if isCasesOnRecursor env c then
    return ← after fun a => do withTransparency .all <| whnfCore (← unfoldDefinition (mkAppN f (← a.getAppArgs.mapM fun x => opened x)))
  match env.find? c with
  | some (.defnInfo d) =>
    if (← isRecursiveDefinition c) || [``List.eraseDups, ``List.flatMap].contains c then
      let some o := known | throwError "no rule for {f}"
      return ← piece e o
    after (all := true) fun a => return (d.value.instantiateLevelParams d.levelParams us).beta a.getAppArgs
  | _ => piece e (← run e)

/-- `s = v.out` for a literal -/
def literal (s : Expr) : M (Expr × Expr) := do
  let .lit (.strVal x) ← opened s | throwError "{s} is no literal"
  let v := app ``Read.String.mk #[nat x.length, nat (Read.String.of x).code]
  return (v, ← checked (app ``Read.String.out #[v]) s >>= (mkEqSymm ·))
unsafe def stringOf (s : Expr) : M (Expr × Expr) := do
  let (v, h) ← literal s
  return (v, app ``string_of #[s, v, v, h, ← byRfl (app ``again #[v]) v])
unsafe def textOf (l : Expr) : M (Expr × Expr) := do
  let τ := mkConst ``Text
  let mut (l', t, steps) := (l, ← valueOf τ (unsafeCast ({} : Text)), #[])
  repeat
    let some (s, r) ← members l' | break
    let (v, h) ← literal s
    let u ← valueOf τ (unsafeCast ((unsafeCast (← unquote t) : Text).more (unsafeCast (← unquote v))))
    steps := steps.push (s, r, v, t, u, h, ← byRfl (app ``Read.Text.more #[t, v]) u)
    l' := r; t := u
  let h := steps.foldr (fun (s, r, v, a, u, h, e) k => app ``text_go #[s, r, v, a, u, t, h, e, k]) (← mkEqRefl t)
  return (t, ← mkExpectedTypeHint h (← eqOf (app ``Read.Text.of #[l]) t))

/-- `l.map g = t`, from the equations of the members -/
def mapped (g l t : Expr) (one : Expr → M (Expr × Expr)) : M (Expr × Expr) := do
  let .forallE _ α β _ ← whnf (← inferType g) | unreachable!
  let mut (l', xs) := (l, #[])
  repeat
    let some (a, r) ← members l' | break
    xs := xs.push (a, r, ← one a); l' := r
  let nil := mkApp (.const ``List.nil [0]) β
  let r := xs.foldr (fun (a, r, x, h) (t, k) => (cons β x t, app ``map_one #[α, β, g, a, r, x, t, h, k])) (nil, ← mkEqRefl nil)
  return if t.isMVar then r else (t, r.2)
/-- `l.map g = t` in pieces of `k` members -/
def mapsTo (g l t : Expr) (k : Nat) : M Expr := do
  let .forallE _ α β _ ← whnf (← inferType g) | unreachable!
  let mut (l, t, steps) := (l, t, #[])
  while (← members l).isSome do
    let ((j, l'), (_, t')) := (← further l k, ← further t k)
    steps := steps.push (j, l, l', t', t, ← byRfl (app ``mapOnto #[α, β, g, nat j, l, t']) (← pair l' t))
    l := l'; t := t'
  return steps.foldr (fun (j, l, l', t', t, h) k => app ``map_go #[α, β, g, nat j, l, l', t', t, h, k]) (← mkEqRefl t)

/-- A proof of `program sw text = some P`, or for a short text of `program sw text = none` -/
unsafe def reads (sw text : Expr) (P : Option Expr) : M Expr := do
  let (w, a) ← stringOf sw
  let (t, b) ← textOf text
  let ty ← instantiateForall (← getConstInfo ``program_eq).type #[sw, text, w, t]
  let header := (ty.bindingBody!.bindingBody!.bindingBody!.bindingBody!.bindingBody!.bindingDomain!.eq?.get!).2.1.appFn!.appArg!
  let (hs, c) ← mapped header (mkConst ``_root_.NistP.Edge.C.system) (← mkFreshExprMVar none) fun h => do
    let h ← opened h
    let ((x, p), (y, q)) := (← stringOf h.appFn!.appArg!, ← textOf (← mkListLit (mkConst ``_root_.String) [h.appArg!]))
    return (← pair x y, ← mkAppM ``pair_eq #[p, q])
  let files := cons (← whnf (← inferType hs)).appArg! (← pair (app ``Read.String.mk #[nat 0, nat 1]) t) hs
  let whole := app ``Read.NistP.Edge.C.reading #[app ``Read.NistP.Edge.C.switches #[w], files]
  let some P := P | do
    let (r, d) ← piece whole (← run whole)
    return app ``program_none #[sw, text, w, t, hs, (← opened r).appArg!, a, b, c, d]
  let (r, d) ← ev whole
  let r ← opened (← opened (← opened r).appArg!).appArg!
  let (#[fs, ds], #[gs, es]) := (r.getAppArgs, (← opened P).getAppArgs) | unreachable!
  let ty ← instantiateForall (← getConstInfo ``out_eq).type #[fs, ds, gs, es]
  let fn (t : Expr) := t.eq?.get!.2.1.appFn!.appArg!
  let p ← mapsTo (← named (fn ty.bindingDomain!)) fs gs 8
  let rest ← IO.mkRef es
  let (_, q) ← mapped (fn ty.bindingBody!.bindingDomain!) ds es fun x => do
    let some (y, more) ← members (← rest.get) | throwError "the data differ"
    rest.set more
    let (x, y') := (← opened x, ← opened y)
    return (y, ← mkAppM ``pair_eq #[← mkEqRefl x.appFn!.appArg!, ← mapsTo (mkConst ``Read.NistP.Edge.Init.out) x.appArg! y'.appArg! 256])
  return app ``program_eq #[sw, text, w, t, hs, r, P, a, b, c, d, app ``out_eq #[fs, ds, gs, es, p, q]]

/-- `c_read N "switches" T P` proves `theorem N : program "switches" T = some P`, and without `P`, `= none`. -/
elab "c_read " n:ident sw:str text:ident P:(ident)? : command => Command.liftTermElabM <| roomy do
  let (sw, text, P) := (mkStrLit sw.getString, mkConst (← realizeGlobalConstNoOverload text), ← P.mapM fun P => return mkConst (← realizeGlobalConstNoOverload P))
  let value ← M.run (unsafe reads sw text P)
  let ty := mkConst ``_root_.NistP.Edge.Program
  let type ← eqOf (app ``program #[sw, text]) (P.elim (mkApp (.const ``Option.none [0]) ty) (mkApp2 (.const ``Option.some [0]) ty))
  withOptions (maxRecDepth.set · 100000000) <| addDecl <| .thmDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type, value }

end NistP.Stage
