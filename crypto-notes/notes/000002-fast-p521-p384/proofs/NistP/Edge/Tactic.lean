import NistP.Edge.Solve
/-!
# The tactic `edge`

`edge` steps through read code until a loop, a branch that it cannot decide or merge, a call for which it has no
theorem, or the end.  Side conditions that it cannot show are left as goals.
-/
namespace NistP.Edge
section
variable {v : Array Val} {m : Mem}
theorem Nat'.intro {k : Nat → Array Val → Mem → Prop} {n : Nat} (h : k n v m) : Nat' k (.int n) v m := h
theorem Fn'.intro {k : String → Array Val → Mem → Prop} {f : String} (h : k f v m) : Fn' k (.fn f) v m := h
theorem Ptr4.intro {k : Nat → Nat → Nat → Nat → Array Val → Mem → Prop} {p : Ptr} {a b c d : Nat} (e : p = ⟨a, b, c, d⟩)
    (h : k a b c d v m) : Ptr4 k (.ptr p) v m := by subst e; exact h
theorem onRet.intro {b : Nat} {K : Val → Mem → Prop} {w : Val}
    (h : Eqn (w.outlive b) fun w => Eqn (m.shrink b) fun m => K w m) : onRet b K (.ret w) v m := h
theorem onEnd.ret {b : Nat} {J : Jump → Array Val → Mem → Prop} {w : Val} (h : Eqn (w.outlive b) fun w =>
    Eqn (v.map (·.outlive b)) fun v => Eqn (m.shrink b) fun m => J (.ret w) v m) : onEnd b J (.ret w) v m := h
theorem onEnd.brk {b : Nat} {J : Jump → Array Val → Mem → Prop}
    (h : Eqn (v.map (·.outlive b)) fun v => Eqn (m.shrink b) fun m => J .brk v m) : onEnd b J .brk v m := h
theorem onEnd.cont {b : Nat} {J : Jump → Array Val → Mem → Prop}
    (h : Eqn (v.map (·.outlive b)) fun v => Eqn (m.shrink b) fun m => J .cont v m) : onEnd b J .cont v m := h
variable {N : Array Val → Mem → Prop} {E J : Jump → Array Val → Mem → Prop} {Q : Val → Array Val → Mem → Prop} {w : Val}
theorem onTurn.cont (h : N v m) : onTurn N E .cont v m := h
theorem onTurn.brk (h : E .brk v m) : onTurn N E .brk v m := h
theorem onTurn.ret (h : E (.ret w) v m) : onTurn N E (.ret w) v m := h
theorem Jump.leave.brk (h : Q .unset v m) : Jump.leave Q J .brk v m := h
theorem Jump.leave.ret (h : J (.ret w) v m) : Jump.leave Q J (.ret w) v m := h
theorem ite_yes (p : Prop) [Decidable p] (h : p) (α : Type) (a b : α) : ite p a b = a := by simp [h]
theorem ite_no (p : Prop) [Decidable p] (h : ¬p) (α : Type) (a b : α) : ite p a b = b := by simp [h]
theorem Ran.args {P X f a a' r m'} (e : a = a') (h : Ran P X f a' m r m') : Ran P X f a m r m' := e ▸ h
theorem Call.args {P X f a a' K} (e : a = a') (h : Call P X f a' m K) : Call P X f a m K := e ▸ h
theorem St.value {P X f a K r r' m'} (h : Ran P X f a m r m') (e : r = r') (k : Eqn m' fun m' => K r' m') : Call P X f a m K :=
  St.ran (e ▸ h) k
end

namespace Tac
open Lean Meta Elab Tactic

def rules : List (Name × Name) :=
  [(``Code.unset, ``Wp.unset), (``Code.num, ``Wp.num), (``Code.fn, ``Wp.fn), (``Code.glob, ``St.glob), (``Code.get, ``Wp.get),
   (``Code.set, ``St.set), (``Code.bin, ``Wp.bin), (``Code.cast, ``St.cast), (``Code.step, ``St.step), (``Code.narrow, ``St.narrow),
   (``Code.span, ``St.span), (``Code.toInt, ``St.toInt), (``Code.toPtr, ``Wp.toPtr), (``Code.load, ``St.load), (``Code.store, ``St.store),
   (``Code.probe, ``St.probe), (``Code.copy, ``St.copy), (``Code.fill, ``St.fill), (``Code.apart, ``St.apart), (``Code.alloca, ``St.alloca),
   (``Code.scope, ``St.scope), (``Code.seq, ``Wp.seq), (``Code.ite, ``St.ite), (``Code.brk, ``Wp.brk), (``Code.cont, ``Wp.cont),
   (``Code.ret, ``Wp.ret), (``Code.call, ``Wp.call)]

def opLemmas : Op → List Name
  | .add => [``Ar.add_lt, ``Ar.add_wrap, ``Ar.add_small] | .sub => [``Ar.sub_le, ``Ar.sub_wrap, ``Ar.sub_small, ``Ar.sub_below, ``Ar.sub_neg]
  | .mul => [``Ar.mul_lt, ``Ar.mul_wrap, ``Ar.mul_small] | .div => [``Ar.div_u, ``Ar.div_small] | .mod => [``Ar.mod_u, ``Ar.mod_small]
  | .and => [``Op.and'] | .or => [``Op.or'] | .xor => [``Op.xor'] | .shl => [``Ar.shl_lt, ``Ar.shl_wrap, ``Ar.shl_small]
  | .shr => [``Ar.shr_u, ``Ar.shr_small] | .lt => [``Op.lt_unsigned, ``Ar.lt_small] | .le => [``Op.le_unsigned, ``Ar.le_small]
  | .gt => [``Op.gt_unsigned, ``Ar.gt_small] | .ge => [``Op.ge_unsigned, ``Ar.ge_small] | .eq => [``Ar.eq] | .ne => [``Ar.ne]
  | _ => []
def opOf (e : Expr) : Option Op :=
  [Op.add, .sub, .mul, .div, .mod, .and, .or, .xor, .shl, .shr, .lt, .le, .gt, .ge, .eq, .ne, .ctz, .clz].zip
    [``Op.add, ``Op.sub, ``Op.mul, ``Op.div, ``Op.mod, ``Op.and, ``Op.or, ``Op.xor, ``Op.shl, ``Op.shr, ``Op.lt, ``Op.le, ``Op.gt,
     ``Op.ge, ``Op.eq, ``Op.ne, ``Op.ctz, ``Op.clz] |>.findSome? fun (o, n) => if e.isConstOf n then some o else none

def code (c : Expr) : MetaM Expr := do
  let c ← whnfD c
  pure (mkAppN c.getAppFn (c.getAppArgs.map fun a => match a.rawNatLit? with | some n => mkNatLit n | none => a))

partial def plain (c : Expr) : MetaM Bool := do
  let c ← code c
  let .const n _ := c.getAppFn | return false
  if [``Code.store, ``Code.copy, ``Code.fill, ``Code.call, ``Code.loop, ``Code.brk, ``Code.cont, ``Code.ret, ``Code.scope,
      ``Code.alloca, ``Code.stop].contains n then return false
  c.getAppArgs.allM fun a => do if (← inferType a).isConstOf ``Code then plain a else pure true

/-- Closes `g` by `e` applied to a new goal. -/
def next (g : MVarId) (e : Expr) : MetaM MVarId := do
  let t ← whnfCore (← inferType e)
  let g' ← mkFreshExprSyntheticOpaqueMVar t.bindingDomain!.headBeta (← g.getTag)
  g.assign (mkApp e g')
  pure g'.mvarId!
/-- The same for a lemma whose conclusion is the goal and whose last premise is the new goal. -/
def nextBy (g : MVarId) (n : Name) (given : Array Expr := #[]) : MetaM MVarId := do
  let c ← mkConstWithFreshMVarLevels n
  let ty ← inferType c
  let (xs, bs, r) ← forallMetaBoundedTelescope ty ty.getForallArity
  unless ← withReducible (isDefEq r (← g.getType)) do throwError "{n} does not apply"
  let ex := (xs.zip bs).filter (·.2.isExplicit) |>.map (·.1)
  for (x, h) in ex.zip given do
    unless ← isDefEq (← inferType x) (← inferType h) do throwError "{n}: {← inferType h} is not {← inferType x}"
    x.mvarId!.assign h
  next g (← instantiateMVars (mkAppN c xs.pop))

def some' (ty a : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) ty a
def under (f : Expr) (h e : Expr) : MetaM Expr := do mkEqTrans h (← mkCongrArg f e)

def optional (o : Expr) : E (Option (Expr × Expr)) := do
  let someNat := mkApp (mkConst ``Option.some [0]) nat
  let fin (r : Option (Expr × Expr)) : E (Option (Expr × Expr)) := do
    let some (r, h) := r | return none
    let (r', e) ← norm r.appArg!
    pure (some (r', ← under someNat h e))
  let known : E (Option (Expr × Expr)) := do
    for d in ← getLCtx do
      if let some (_, a, r) := (← instantiateMVars d.type).eq? then
        if r.isAppOf ``Option.some && (← withReducible (isDefEq a o)) then return some (r.appArg!, d.toExpr)
    pure none
  match o.getAppFnArgs with
  | (``Op.eval, #[op, t, a, b]) =>
    let some o' := opOf (← whnf op) | return none
    if let (some x, some y) := (lit? a, lit? b) then
      let some r := o'.eval (← tyVal t) x y | throwError "no meaning: {o}"
      return some (mkNatLit r, ← reflAt o (some' nat (mkNatLit r)))
    fin (← tryLemmas (mkAppN o.getAppFn #[← whnf op, t, a, b]) (opLemmas o'))
  | (``stepTo, _) => fin (← tryLemmas o [``Ar.step_up, ``Ar.step_up_small, ``Ar.step_down, ``Ar.step_back])
  | (``Option.filter, #[_, _, x]) =>
    let a := x.getAppArgs
    let (v, i) := (a[a.size - 2]!, a[a.size - 1]!)
    let (some l, some i') := (arrayElems v, lit? i) | return none
    let some w := l[i']? | throwError "no variable {i}"
    if w.isConstOf ``Val.unset then throwError "variable {i} has no value"
    let k ← must' (isSet w) m!"variable {i} may have no value: {w}"
    pure (some (w, mkAppN (mkConst ``Ly.get_some) #[v, i, w, ← reflAt x (some' (mkConst ``Val) w), k]))
  | (``decode, #[c]) =>
    if c.isAppOfArity ``parts 1 then return some (c.appArg!, mkApp (mkConst ``decode_parts) c.appArg!)
    if let some r ← known then return some r
    unless c.isAppOfArity ``bytes 1 do return none
    let (z, e) ← norm (mkApp (mkConst ``unle) c.appArg!)
    pure (some (mkApp (mkConst ``Val.int) z, mkAppN (mkConst ``Ly.decode_eq) #[c.appArg!, z, e]))
  | (``encode, #[n, w]) =>
    if w.isAppOf ``Val.int then
      let (s, e) ← norm (mkApp2 (mkConst ``le) n w.appArg!)
      return some (mkApp (mkConst ``bytes) s, mkAppN (mkConst ``Ly.encode_eq) #[n, s, w.appArg!, e])
    if lit? n != some 8 then return none
    if w.isAppOf ``Val.ptr then return some (mkApp (mkConst ``parts) w, mkApp (mkConst ``encode_ptr) w.appArg!)
    if w.isAppOf ``Val.fn then return some (mkApp (mkConst ``parts) w, mkApp (mkConst ``encode_fn) w.appArg!)
    pure none
  | (``Val.truth, #[w]) =>
    let b := mkConst ``Bool
    if w.isAppOf ``Val.ptr || w.isAppOf ``Val.fn then return some (mkConst ``Bool.true, ← reflAt o (some' b (mkConst ``Bool.true)))
    unless w.isAppOf ``Val.int do return none
    let n := w.appArg!
    if let some k := lit? n then return some (toExpr (k != 0), ← reflAt o (some' b (toExpr (k != 0))))
    let h ← if n.isAppOfArity ``Bool.toNat 1 && n.appArg!.isAppOfArity ``Decidable.decide 2 then
        pure (mkAppN (mkConst ``Ar.truth_decide) n.appArg!.getAppArgs) else pure (mkApp (mkConst ``Ar.truth_int) n)
    pure (some ((← inferType h).appArg!.appArg!, h))
  | _ => known

def outliveVal (w b : Expr) : E (Expr × Expr) := do
  let e := mkApp2 (mkConst ``Val.outlive) b w
  if let some h ← beforeOf w b then return (w, mkAppN (mkConst ``Ly.outlive_of) #[b, w, h])
  if w.isAppOf ``Val.ptr then
    if let some h ← arith (← leE b (blkE w.appArg!)) then return (mkConst ``Val.unset, mkAppN (mkConst ``Ly.outlive_dead) #[b, w.appArg!, h])
  pure (e, ← mkEqRefl e)

def equal (x : Expr) (stop : Option Expr) : E (Expr × Expr) := do
  match x.getAppFnArgs with
  | (``Ty.pat, #[t, a]) =>
    if let some n := lit? a.appArg! then
      let r := mkNatLit ((← tyVal t).pat ((← tyVal a.appFn!.appArg!).val n))
      return (r, ← reflAt x r)
    let some (r, h) ← tryLemmas x [``Ar.cast_u_lt, ``Ar.cast_u, ``Ar.cast_s_lt, ``Ar.cast_s, ``Ar.cast_down] | return (x, ← mkEqRefl x)
    let (r', e) ← norm r
    pure (r', ← mkEqTrans h e)
  | (``Mem.write, #[m, _, _]) => normMem x (stop <|> some m)
  | (``Mem.read, #[m, p, n]) => readMem m p n
  | (``Mem.extent, #[m, b]) => extentOf m b
  | (``Array.shrink, #[_, m, k]) => shrinkTo m k
  | (``Array.size, _) => normLen x
  | (``Val.outlive, #[b, w]) => outliveVal w b
  | (``Array.map, #[_, _, f, v]) =>
    let some l := arrayElems v | return (x, ← mkEqRefl x)
    let b := f.bindingBody!.appFn!.appArg!
    let mut (r, acc, src) := (mkApp (mkConst ``Ly.map_nil) f, #[], #[])
    for w in l.reverse do
      let (w', h) ← outliveVal w b
      r := mkAppN (mkConst ``Ly.map_cons) #[f, w, w', ← valList src.reverse, ← valList acc.reverse, h, r]
      acc := acc.push w'; src := src.push w
    pure (← valArray acc.reverse, mkAppN (mkConst ``Ly.map_array) #[f, ← valList l, ← valList acc.reverse, r])
  | _ => if (← inferType x).isConstOf ``Mem || (← inferType x).isAppOf ``Array then pure (x, ← mkEqRefl x) else norm x

def iteVal (p inst a b : Expr) : MetaM (Option Expr) := do
  if a == b then return some a
  if a.isAppOf ``Val.int && b.isAppOf ``Val.int then
    return some (mkApp (mkConst ``Val.int) (mkAppN (mkConst ``ite [1]) #[nat, p, inst, a.appArg!, b.appArg!]))
  if a.isAppOf ``Val.ptr || b.isAppOf ``Val.ptr then return none
  pure (some (mkAppN (mkConst ``ite [1]) #[mkConst ``Val, p, inst, a, b]))

structure Env where
  extra : Array Expr
  specs : Array Term
  tell : Bool

abbrev Rest := Option (MVarId × Ctx × Option Expr) × List MVarId

def literal (g : MVarId) (t : Expr) (c : Ctx) : MetaM (MVarId × Expr) := do
  let a := t.getAppArgs
  let fix (e : Expr) : MetaM Expr := do
    let e' := e.headBeta
    if e' == e then pure e else pure (← dsimp e' (← Simp.mkContext { failIfUnchanged := false }) c.procs).1
  let t' := mkAppN t.getAppFn ((a.set! 3 (← fix a[3]!)).set! 4 (← if a[4]!.isAppOf ``Array.push && a[4]!.appFn!.appArg!.isAppOf ``Array.push then pure a[4]! else openMem (← fix a[4]!)))
  if t' == t then pure (g, t) else pure (← g.replaceTargetDefEq t', t')

/-- Applies a theorem on a call.  Gives the goals for its premises that are left, and the goal that follows. -/
def useSpec (g : MVarId) (spec : Expr) (c : Ctx) : MetaM (Option (Array MVarId × MVarId × Bool)) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let #[P, X, f, args, m, K] := t.getAppArgs | return none
  let (xs, _, r) ← forallMetaTelescope (← instantiateMVars (← inferType spec))
  let r := r.headBeta
  unless r.isAppOfArity ``Ran 7 || r.isAppOfArity ``Call 6 do throwError "not a theorem on a call: {r}"
  let s := r.getAppArgs
  unless (← isDefEq s[2]! f) && (← isDefEq s[0]! P) && (← isDefEq s[1]! X) && (← withReducible (isDefEq s[4]! m)) do return none
  let (some given, some wanted) := (listElems args, listElems s[3]!) | return none
  unless given.size == wanted.size do return none
  let mut lens : Lengths := #[]
  for (a, b) in given.zip wanted do
    let b ← instantiateMVars b
    if b.isMVar || b.isApp && b.appArg!.isMVar then discard (isDefEq a b)
    else if b.isAppOf ``Val.int && a.isAppOf ``Val.int && b.appArg!.isAppOfArity ``List.length 2 then lens := lens.push (b.appArg!.appArg!, a.appArg!)
  let mut todo := #[]
  for x in xs do
    let u ← instantiateMVars (← inferType x)
    if !(← x.mvarId!.isAssigned) && (← isProp u) then
      todo := todo.push x
      if let some (_, a, b) := u.eq? then
        if a.isAppOfArity ``List.length 2 then lens := lens.push (a.appArg!, b)
        if a.isAppOfArity ``Mem.room 4 then lens := lens.push (a.getAppArgs[1]!, a.getAppArgs[2]!)
  for _ in [0:2] do
    let mut left := #[]
    for x in todo do
      if ← x.mvarId!.isAssigned then continue
      match ← (side (← inferType x) lens).run c with
      | some h => x.mvarId!.assign h
      | none => left := left.push x
    todo := left
  let mut goals := todo.map (·.mvarId!)
  let mut e ← mkEqRefl (← valList #[])
  for (a, b) in (given.zip wanted).reverse do
    let b ← instantiateMVars b
    let h ← match ← (valEq a b).run c with
      | some h => pure h
      | none => do let k ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b); goals := goals.push k.mvarId!; pure k
    e ← mkAppM ``Ly.arrays #[h, e]
  for x in xs do if !(← x.mvarId!.isAssigned) && !todo.contains x then goals := goals.push x.mvarId!
  let h ← instantiateMVars (mkAppN spec xs)
  if r.isAppOf ``Ran then
    let h ← mkAppM ``Ran.args #[e, h]
    let v ← instantiateMVars s[5]!
    let ev ← if v.isAppOf ``Val.int then do mkCongrArg (mkConst ``Val.int) (← (norm v.appArg!).run c).2 else mkEqRefl v
    return some (goals, ← nextBy g ``St.value #[h, ev], false)
  let h ← mkAppM ``Call.args #[e, h]
  let K' ← withLocalDeclD `r (mkConst ``Val) fun r => withLocalDeclD `m (mkConst ``Mem) fun m' => do
    mkForallFVars #[r, m'] (← mkArrow (mkApp2 (← instantiateMVars s[5]!) r m').headBeta
      (mkApp3 (mkConst ``Eqn) (mkConst ``Mem) m' (← withLocalDeclD `m (mkConst ``Mem) fun z => mkLambdaFVars #[z] (mkApp2 K r z).headBeta)))
  let k ← mkFreshExprSyntheticOpaqueMVar K' (← g.getTag)
  g.assign (← mkAppOptM ``Call.mono #[P, X, m, f, args, none, K, h, k])
  pure (some (goals, k.mvarId!, true))

/-- Facts from the lemmas of the user whose last premise a hypothesis meets, such as the lengths of states, as hypotheses. -/
def derive (g : MVarId) (extra : Array Expr) : MetaM MVarId := g.withContext do
  let mut g := g
  for e in extra do
    let ty ← inferType e
    if ty.getForallArity == 0 then continue
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let r ← observing? do
        let (xs, _, _) ← forallMetaTelescope ty
        let some x := xs.back? | failure
        unless ← isDefEq (← inferType x) d.type do failure
        x.mvarId!.assign d.toExpr
        let p := (← instantiateMVars (mkAppN e xs)).headBeta
        if p.hasExprMVar then failure
        pure p
      if let some p := r then
        let t ← instantiateMVars (← inferType p)
        if (← (← getLCtx).findDeclM? fun d' => do pure (if ← isDefEq d'.type t then some () else none)).isNone then
          g ← g.assert (← mkFreshUserName `fact) t p
          g := (← g.intro1P).2
  pure g

partial def takeApart (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← h.getType)
  if t.isAppOfArity ``And 2 then
    let #[s] ← g.cases h | pure g
    let (a, b) := (s.fields[0]!.fvarId!, s.fields[1]!.fvarId!)
    let n ← mkFreshUserName `h
    let g ← s.mvarId.rename b n
    let g ← takeApart g a
    g.withContext do takeApart g (← getLocalDeclFromUserName n).fvarId
  else if t.isAppOfArity ``Exists 2 then
    let #[s] ← g.cases h #[{ varNames := [t.appArg!.bindingName!] }] | pure g
    takeApart s.mvarId s.fields[1]!.fvarId!
  else if t.isEq && t.appFn!.appArg!.isFVar then (try subst g h catch _ => pure g) else pure g

mutual
partial def go (env : Env) (g : MVarId) (c : Ctx) : TacticM (List MVarId) := do
  let mut now := (g, c, none)
  let mut left := []
  repeat
    let s ← saveState
    let (r, l) ← try step env now.1 now.2.1 now.2.2 catch e => do
      s.restore
      if env.tell then logInfo e.toMessageData
      pure (none, [now.1])
    match r with
    | some n => now := n; left := left ++ l
    | none => return l ++ left
  pure []

partial def step (env : Env) (g : MVarId) (c : Ctx) (stop : Option Expr) : TacticM Rest := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let a := t.getAppArgs
  let on (g : MVarId) : TacticM Rest := pure (some (g, c, none), [])
  let by' (n : Name) (given : Array Expr := #[]) : TacticM Rest := do on (← nextBy (← g.replaceTargetDefEq t) n given)
  let halt : TacticM Rest := do pure (none, [← g.replaceTargetDefEq t])
  match t.getAppFn.constName?, a.size with
  | some ``Wp, 7 =>
    let (g, t) ← literal g t c
    let a := t.getAppArgs
    let k ← code a[2]!
    let some r := rules.lookup k.getAppFn.constName! | pure (none, [← g.replaceTargetDefEq (mkAppN t.getAppFn (a.set! 2 k))])
    on (← next g (mkAppN (mkConst r) (#[a[0]!, a[1]!, a[3]!, a[4]!, a[5]!, a[6]!] ++ k.getAppArgs)))
  | some ``Wps, 7 =>
    let k ← code a[2]!
    if k.isConstOf ``Code.nil then on (← next g (mkAppN (mkConst ``Wp.nil) #[a[0]!, a[1]!, a[3]!, a[4]!, a[6]!, a[5]!]))
    else on (← next g (mkAppN (mkConst ``St.arg) (#[a[0]!, a[1]!, a[3]!, a[4]!, a[6]!] ++ k.getAppArgs ++ #[a[5]!])))
  | some ``Nat', 4 => if a[1]!.isAppOf ``Val.int then by' ``Nat'.intro else halt
  | some ``Fn', 4 => if a[1]!.isAppOf ``Val.fn then by' ``Fn'.intro else halt
  | some ``Ptr4, 4 =>
    unless a[1]!.isAppOf ``Val.ptr do return ← halt
    by' ``Ptr4.intro #[← reflAt a[1]!.appArg! (mkAppN (mkConst ``Ptr.mk) (ptrParts a[1]!.appArg!))]
  | some ``Put, 4 =>
    let (some l, some x) := (arrayElems a[0]!, lit? a[1]!) | halt
    unless x < l.size do throwError "no variable {x}"
    let v ← valArray (l.set! x a[2]!)
    by' ``Put.intro #[← mkDecideProof (← ltE a[1]! (mkApp2 (mkConst ``Array.size [0]) (mkConst ``Val) a[0]!)),
      ← reflAt (mkAppN (mkConst ``Array.setIfInBounds [0]) #[mkConst ``Val, a[0]!, a[1]!, a[2]!]) v]
  | some ``Need, 2 =>
    match ← (side a[0]!).run c with
    | some h => on (← next g (mkApp3 (mkConst ``Need.intro) a[0]! a[1]! h))
    | none =>
      let s ← mkFreshExprSyntheticOpaqueMVar (← (lenSimp a[0]!).run c >>= fun r => pure (if r.proof?.isNone then r.expr else a[0]!)) `side
      pure (some (← next g (mkApp3 (mkConst ``Need.intro) a[0]! a[1]! s), c, none), [s.mvarId!])
  | some ``Eqn, 3 => do
    let (y, e) ← (equal a[1]! stop).run c
    on (← next g (mkAppN (mkConst ``Eqn.intro) #[a[0]!, a[1]!, y, a[2]!, e]))
  | some ``Opt, 3 => do
    let some (y, e) ← (optional a[1]!).run c | halt
    on (← next g (mkAppN (mkConst ``Opt.intro) #[a[0]!, a[1]!, y, a[2]!, e]))
  | some ``If, 3 =>
    if a[0]!.isConstOf ``Bool.true then return ← by' ``If.yes
    if a[0]!.isConstOf ``Bool.false then return ← by' ``If.no
    unless a[0]!.isAppOfArity ``Decidable.decide 2 do return ← halt
    let (p, inst) := (a[0]!.appFn!.appArg!, a[0]!.appArg!)
    if let some h ← (arith p).run c then return ← by' ``If.pos #[h]
    if let some h ← (arith (mkNot p)).run c then return ← by' ``If.neg #[h]
    let w := a[1]!.getAppArgs
    unless a[1]!.isAppOfArity ``Wp 7 && (← plain w[2]!) && (← plain a[2]!.getAppArgs[2]!) do return ← halt
    let s ← saveState
    try
      let arm (q k : Expr) : TacticM (Expr × Expr × Expr × List MVarId) := do
        let x ← mkFreshExprMVar (mkConst ``Val)
        let v ← mkFreshExprMVar (← inferType w[3]!)
        let h ← mkFreshExprSyntheticOpaqueMVar (← mkArrow q (mkAppN (mkConst ``Wp) #[w[0]!, w[1]!, k, w[3]!, w[4]!,
          mkApp3 (mkConst ``Done) x v w[4]!, mkConst ``Never]))
        let rest ← go env (← h.mvarId!.intro1).2 c
        unless ← x.mvarId!.isAssigned do throwError "open"
        pure (← instantiateMVars x, ← instantiateMVars v, h, rest)
      let (x1, v1, h1, r1) ← arm p w[2]!
      let (x2, v2, h2, r2) ← arm (mkNot p) a[2]!.getAppArgs[2]!
      let some x ← iteVal p inst x1 x2 | throwError "pointers"
      let (some l1, some l2) := (arrayElems v1, arrayElems v2) | throwError "variables"
      let l ← (l1.zip l2).mapM fun (u, u') => do
        let some y ← iteVal p inst u u' | throwError "pointers"
        pure y
      let v ← valArray l
      let same (q y z : Expr) (n : Name) : TacticM Expr := do
        withLocalDeclD `h q fun h => do
          let th ← ({} : SimpTheorems).add (.other n) #[] (mkApp3 (mkConst n) p inst h)
          let ctx ← Simp.mkContext { failIfUnchanged := false } #[th] (← getSimpCongrTheorems)
          let eq (u u' : Expr) : MetaM Expr := do
            let (r, r') := ((← simp u ctx).1, (← simp u' ctx).1)
            mkEqTrans (← r.getProof' u) (← mkEqSymm (← r'.getProof' u'))
          mkLambdaFVars #[h] (← mkAppM ``And.intro #[← eq x y, ← eq v z])
      let g' ← next g (mkAppN (mkConst ``St.merge) #[w[0]!, w[1]!, w[3]!, w[4]!, w[5]!, w[6]!, p, inst, w[2]!, a[2]!.getAppArgs[2]!,
        x, x1, x2, v, v1, v2, h1, h2, ← same p x1 v1 ``ite_yes, ← same (mkNot p) x2 v2 ``ite_no])
      let g' ← if x.isAppOf ``Val.int then g'.replaceTargetDefEq (mkApp3 (mkConst ``Eqn) nat x.appArg!
          (← withLocalDeclD `r nat fun r => mkLambdaFVars #[r] (mkApp3 w[5]! (mkApp (mkConst ``Val.int) r) v w[4]!))) else pure g'
      return (some (g', c, none), r1 ++ r2)
    catch e =>
      s.restore
      if env.tell then logInfo m!"no merge: {e.toMessageData}"
      halt
  | some ``Done, 6 =>
    if (← isDefEq a[0]! a[3]!) && (← isDefEq a[1]! a[4]!) && a[2]! == a[5]! then
      g.assign (mkApp3 (mkConst ``Done.intro) a[3]! a[4]! a[5]!); pure (none, [])
    else halt
  | some ``onRet, 5 => by' ``onRet.intro
  | some ``onEnd, 5 => by' (``onEnd ++ .mkSimple a[2]!.getAppFn.constName!.getString!)
  | some ``onTurn, 5 => by' (``onTurn ++ .mkSimple a[2]!.getAppFn.constName!.getString!)
  | some ``Jump.leave, 5 => by' (``Jump.leave ++ .mkSimple a[2]!.getAppFn.constName!.getString!)
  | some ``Call, 6 =>
    let g ← g.replaceTargetDefEq t
    for s in env.specs do
      let st ← saveState
      let e ← Term.withSynthesize (postpone := .yes) (elabTermForApply s (mayPostpone := false))
      if let some (goals, g', more) ← useSpec g e c then
        if !more then return (some (g', c, some a[4]!), goals.toList)
        let (xs, g') ← g'.introN 3 [`r, `m', `hr]
        let g' ← takeApart g' xs[2]!
        let g' ← derive g' env.extra
        return (some (g', ← g'.withContext (gather env.extra), some a[4]!), goals.toList)
      st.restore
    pure (none, [g])
  | some ``And, 2 =>
    let l ← mkFreshExprSyntheticOpaqueMVar a[0]!
    let r ← mkFreshExprSyntheticOpaqueMVar a[1]!
    g.assign (mkApp4 (mkConst ``And.intro) a[0]! a[1]! l r)
    pure (none, (← go env l.mvarId! c) ++ (← go env r.mvarId! c))
  | some ``Eq, 3 =>
    if a[0]!.isConstOf ``Mem || a[0]!.isAppOf ``Array then
      let rest ← IO.mkRef #[]
      if let some h ← (memSame a[1]! a[2]! rest).run c then g.assign h; return (none, (← rest.get).toList)
    if let some h ← (side t).run c then g.assign h; return (none, [])
    halt
  | _, _ => if let some h ← (side t).run c then g.assign h; pure (none, []) else halt
end

def extras (l : Option (Syntax.TSepArray `term ",")) : TacticM (Array Expr) :=
  ((l.map (·.getElems)).getD #[]).mapM fun s => do
    let e ← Term.withSynthesize (Term.elabTerm s none)
    pure (← abstractMVars (← instantiateMVars e)).expr

/-- `edge [lemmas for values and lengths] calls [theorems on calls]`; `edge?` tells why it stops. -/
syntax (name := edge) "edge" (" [" term,* "]")? (&" calls" " [" term,* "]")? : tactic
@[inherit_doc edge] syntax "edge?" (" [" term,* "]")? (&" calls" " [" term,* "]")? : tactic

/-- The goals in short, without the code that follows. -/
def brief : TacticM Unit := do
  let mut r : MessageData := ""
  for g in ← getUnsolvedGoals do
    r := r ++ (← g.withContext do
      let t := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
      let a := t.getAppArgs
      let cut (e : Expr) : MetaM String := do pure ((toString (← ppExpr e)).take 200).toString
      let vs (v : Expr) : MetaM MessageData := pure <| MessageData.joinSep (((arrayElems v).getD #[v]).toList.zipIdx.filterMap fun (x, i) =>
        if x.isConstOf ``Val.unset || x.isAppOf ``Val.ptr then none else some m!"{i}: {if x.isApp && x.getAppFn.isConst then x.appArg! else x}") ", "
      let w (t : Expr) : MetaM MessageData := do pure m!"{← cut t.getAppArgs[2]!}\n  vars {← vs t.getAppArgs[3]!}\n  mem {t.getAppArgs[4]!}"
      let s ← if t.isAppOfArity ``Wp 7 then w t
        else if t.isAppOfArity ``If 3 then do pure m!"If {a[0]!}\n{← if a[1]!.isAppOfArity ``Wp 7 then w a[1]! else pure ""}"
        else if t.isAppOfArity ``Call 6 then pure m!"Call {a[2]!} {a[3]!}\n  mem {a[4]!}"
        else if t.isAppOfArity ``Again 8 then pure m!"Again\n  vars {← vs a[6]!}\n  mem {a[7]!}"
        else if t.isAppOf ``Opt || t.isAppOf ``Eqn then pure m!"{t.getAppFn} {a[1]!}"
        else if [``Nat', ``Ptr4, ``Fn'].any t.isAppOf then pure m!"{t.getAppFn} {a[1]!}" else pure m!"{t}"
      addMessageContext m!"⊢ [{← g.getTag}] {s}\n")
  logInfo r
elab "edge_show" : tactic => brief

def runEdge (l s : Option (Syntax.TSepArray `term ",")) (tell : Bool) : TacticM Unit := withMainContext do
  let env : Env := ⟨← extras l, (s.map (·.getElems)).getD #[], tell⟩
  let g ← derive (← getMainGoal) env.extra
  g.withContext do
  let c ← gather env.extra
  let t ← IO.monoMsNow
  replaceMainGoal (← go env g c)
  if tell then
    logInfo m!"{(← IO.monoMsNow) - t} ms; calls of omega and their ms: {← c.spent.get}"
    brief
elab_rules : tactic
  | `(tactic| edge $[[$l,*]]? $[calls [$s,*]]?) => runEdge l s false
  | `(tactic| edge? $[[$l,*]]? $[calls [$s,*]]?) => runEdge l s true

/-- Shows a side condition. -/
syntax (name := edgeSide) "edge_side" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| edge_side $[[$l,*]]?) => withMainContext do
    let ex ← extras l
    let g ← derive (← getMainGoal) ex
    g.withContext do
      let some h ← (side (← g.getType)).run (← gather ex) | throwError "edge_side failed"
      g.assign h; replaceMainGoal []

/-- Both ways of a branch. -/
macro "edge_split " h:ident : tactic => `(tactic| refine If.both (fun $h => ?_) (fun $h => ?_))

partial def renamed (ρ γ c : Expr) : MetaM Expr := do
  let c ← code c
  if c.isAppOf ``Code.fn then return mkApp c.appFn! (mkApp ρ c.appArg!)
  if c.isAppOf ``Code.glob then return mkApp c.appFn! (mkApp γ c.appArg!)
  pure (mkAppN c.getAppFn (← c.getAppArgs.mapM fun a => do if (← inferType a).isConstOf ``Code then renamed ρ γ a else pure a))

/-- Enters the function; `h` is `P.Extends Q` or `P.Has Q ρ γ` for a program `Q` that was read, or the look-up of the function. -/
elab "edge_enter " h:term : tactic => withMainContext do
  let mut g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if t.isAppOf ``Ran then g ← nextBy (← g.replaceTargetDefEq t) ``St.ran_of
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let #[_, _, f, args, _, _] := t.getAppArgs | throwError "not a call"
  let mut h ← elabTerm h none
  let u ← instantiateMVars (← inferType h)
  let has := u.isAppOfArity ``Program.Has 4
  if u.isAppOfArity ``Program.Extends 2 || has then
    let f := if has then f.appArg! else f
    let funcs := mkApp (mkConst ``Program.funcs) u.getAppArgs[1]!
    let mut l ← whnfD funcs
    let mut found := none
    while l.isAppOfArity ``List.cons 3 && found.isNone do
      let x ← whnfD l.appFn!.appArg!
      if (← whnfR x.appFn!.appArg!) == f then found := some x.appArg!
      l ← whnfD l.appArg!
    let some F := found | throwError "no function {f}"
    h ← mkAppM (if has then ``Program.Has.funcs else ``Program.Extends.funcs) #[h, f, F, ← reflAt (← mkAppM ``List.lookup #[f, funcs]) (some' (mkConst ``Func) F)]
  let F := (← instantiateMVars (← inferType h)).appArg!.appArg!
  let #[ps, vs, body] := (← whnfD F).getAppArgs | throwError "not a function"
  let (ps, vs) := (← whnfD ps, ← whnfD vs)
  let body ← if has then renamed u.getAppArgs[2]! u.getAppArgs[3]! body.appArg! else pure body
  let (some ps, some vs, some l) := (← (evalNat ps).run, ← (evalNat vs).run, listElems args) | throwError "arguments"
  unless l.size == ps && ps ≤ vs do throwError "number of arguments"
  let (fp, fv) := (mkApp (mkConst ``Func.params) F, mkApp (mkConst ``Func.vars) F)
  let vars ← valArray (l ++ .replicate (vs - ps) (mkConst ``Val.unset))
  let start ← mkAppM ``HAppend.hAppend #[← mkAppM ``List.toArray #[args], ← mkAppM ``Array.replicate #[← mkAppM ``HSub.hSub #[fv, fp], mkConst ``Val.unset]]
  let e ← mkFreshExprMVar (← mkEq start vars)
  let [] ← Tactic.run e.mvarId! (evalTactic (← `(tactic| exact (List.append_toArray ..).trans rfl))) | throwError "variables"
  replaceMainGoal [← nextBy g ``St.enter #[h, ← reflAt (← lenE args) fp, ← mkDecideProof (← leE fp fv), e,
    ← reflAt (mkApp (mkConst ``Func.body) F) body]]

partial def assigned (c : Expr) (acc : Array Nat) : MetaM (Array Nat) := do
  let c ← code c
  let acc := if c.isAppOf ``Code.set || c.isAppOf ``Code.scope then acc.push ((lit? c.getAppArgs[0]!).getD 0) else acc
  c.getAppArgs.foldlM (fun acc a => do if (← inferType a).isConstOf ``Code then assigned a acc else pure acc) acc

def variables (α vs : Expr) (l : Array Expr) (set : Array Nat) : MetaM Expr :=
  withLocalDeclD `a α fun a => do withLocalDeclD `j (← mkArrow nat (mkConst ``Val)) fun j => do
    let some fixed := listElems (mkApp (← instantiateMVars vs) a).headBeta | throwError "a list of pairs is expected"
    let fixed := fixed.map fun p => ((lit? p.appFn!.appArg!).getD 0, p.appArg!)
    mkLambdaFVars #[a, j] (← valArray (l.mapIdx fun i w => match fixed.find? (·.1 == i) with
      | some p => p.2
      | none => if set.contains i || w.isApp && w.getAppFn.isFVar || w.isAppOf ``Val.outlive then mkApp j (mkNatLit i) else w))

/-- `edge_join vars mem inv` at a branch: both ways end in such a state (first goal, each way ends by `edge_again`), and what follows is
shown once from it (second goal: `edge_turn`, then `intro`). -/
elab "edge_join " vs:term:max m:term:max r:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let #[b, x, y] := t.getAppArgs | throwError "not a branch"
  let #[P, X, c, v, m0, Q, J] := x.getAppArgs | throwError "not a branch"
  let c' := y.getAppArgs[2]!
  let some l := arrayElems v | throwError "variables"
  let α0 ← mkFreshTypeMVar
  let _ ← elabTermEnsuringType vs (← mkArrow α0 (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) nat (mkConst ``Val))))
  Term.synthesizeSyntheticMVarsNoPostponing
  let α ← instantiateMVars α0
  let m ← if m.raw.isOfKind ``Lean.Parser.Term.hole then withLocalDeclD `a α fun a => mkLambdaFVars #[a] m0 else elabTerm m none
  let vs ← elabTermEnsuringType vs (← mkArrow α (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) nat (mkConst ``Val))))
  let r ← elabTermEnsuringType r (← mkArrow α (mkSort 0))
  let V ← variables α vs l (← assigned c' (← assigned c #[]))
  let e := mkAppN (mkConst ``St.meet) #[P, X, v, m0, Q, J, α, b, c, c', r, V, m]
  let h ← mkFreshExprSyntheticOpaqueMVar (← whnfCore (← inferType e)).bindingDomain! `ways
  replaceMainGoal [h.mvarId!, ← next g (mkApp e h)]

/-- `edge_loop vars mem inv measure`, four functions of one state `a`: the variables that matter as a list of pairs of
number and value, the memory, a condition, and a number that each turn lowers.  Gives the goal that the loop begins in such a
state (for `edge_again`), and the goal for a turn from `a`, `j` (the other variables that the loop sets) and the condition. -/
elab "edge_loop " vs:term:max m:term:max r:term:max μ:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let #[P, X, c, v, m0, Q, J] := t.getAppArgs | throwError "not code"
  let c ← code c
  unless c.isAppOfArity ``Code.loop 2 do throwError "not a loop"
  let some l := arrayElems v | throwError "variables"
  let α0 ← mkFreshTypeMVar
  let vs ← elabTermEnsuringType vs (← mkArrow α0 (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) nat (mkConst ``Val))))
  Term.synthesizeSyntheticMVarsNoPostponing
  let α ← instantiateMVars α0
  let m ← if m.raw.isOfKind ``Lean.Parser.Term.hole then withLocalDeclD `a α fun a => mkLambdaFVars #[a] m0
    else elabTermEnsuringType m (← mkArrow α (mkConst ``Mem))
  let r ← elabTermEnsuringType r (← mkArrow α (mkSort 0))
  let μ ← elabTermEnsuringType μ (← mkArrow α nat)
  let set ← assigned c #[]
  let V ← variables α vs l set
  let k ← mkFreshExprMVar nat (kind := .natural)
  let h0 ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``Again) #[α, r, μ, V, m, k, v, m0]) `start
  let g' ← next g (mkAppN (mkConst ``St.loop) (#[P, X, v, m0, Q, J, α] ++ c.getAppArgs ++ #[r, μ, V, m, k, h0]))
  replaceMainGoal [h0.mvarId!, g']

/-- A loop that ends before its first turn, or after turns that change neither variables nor memory. -/
elab "edge_exit" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let #[P, X, c, v, m0, Q, J] := t.getAppArgs | throwError "not code"
  let c ← code c
  unless c.isAppOfArity ``Code.loop 2 do throwError "not a loop"
  let α := mkConst ``Unit
  let r ← withLocalDeclD `a α fun a => mkLambdaFVars #[a] (mkConst ``True)
  let μ ← withLocalDeclD `a α fun a => mkLambdaFVars #[a] (mkNatLit 0)
  let jt ← mkArrow nat (mkConst ``Val)
  let V ← withLocalDeclD `a α fun a => withLocalDeclD `j jt fun j => mkLambdaFVars #[a, j] v
  let M ← withLocalDeclD `a α fun a => mkLambdaFVars #[a] m0
  let h0 := mkAppN (mkConst ``Again.intro) #[v, m0, α, r, μ, V, M, mkNatLit 1, mkConst ``Unit.unit,
    ← withLocalDeclD `s nat fun s => mkLambdaFVars #[s] (mkConst ``Val.unset), ← mkDecideProof (← ltE (mkNatLit 0) (mkNatLit 1)),
    mkConst ``True.intro, ← mkEqRefl v, ← mkEqRefl m0]
  let g' ← next g (mkAppN (mkConst ``St.loop) (#[P, X, v, m0, Q, J, α] ++ c.getAppArgs ++ #[r, μ, V, M, mkNatLit 1, h0]))
  let (_, g') ← g'.introN 3
  replaceMainGoal [g']

/-- The state is that of `a`.  Leaves what it cannot show of measure, condition, variables and memory. -/
syntax (name := edgeAgain) "edge_again " term:max (" [" term,* "]")? : tactic
elab_rules : tactic | `(tactic| edge_again $a $[[$l,*]]?) => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
  let #[α, r, μ, V, M, k, v, m] := t.getAppArgs | throwError "not the end of a turn"
  let a ← elabTermEnsuringType a α
  let c ← gather (← extras l)
  let tidy (e : Expr) : MetaM Expr := do pure (← dsimp e.headBeta (← Simp.mkContext { failIfUnchanged := false })).1
  if k.isMVar then k.mvarId!.assign (← addE (mkApp μ a) (mkNatLit 1))
  let some l := arrayElems v | throwError "variables"
  let j ← withLocalDeclD `s nat fun s => do mkLambdaFVars #[s] (← mkAppM ``List.getD #[← valList l, s, mkConst ``Val.unset])
  let goals ← IO.mkRef #[]
  let show' (u : Expr) (n : Name) : TacticM Expr := do
    let u ← tidy (← instantiateMVars u)
    let h ← mkFreshExprSyntheticOpaqueMVar u n
    goals.modify (· ++ (← go ⟨#[], #[], false⟩ h.mvarId! c).toArray)
    pure h
  let h4 ← show' (← mkEq m (mkApp M a)) `memory
  let a ← instantiateMVars a
  let e ← withLocalDeclD `j (← inferType j) fun j0 => do
    let some l' := arrayElems (mkApp2 V a j0).headBeta | throwError "variables"
    let mut e ← mkEqRefl (← valList #[])
    for (x, y) in (l.zip l').reverse do
      let h ← if x == y || y.containsFVar j0.fvarId! then reflAt x (y.replaceFVar j0 j) else show' (← mkEq x y) `value >>= fun h => do hint h (← mkEq x y)
      e ← mkAppM ``Ly.arrays #[h, e]
    pure e
  let h3 ← hint (← mkCongrArg (mkApp (mkConst ``List.toArray [0]) (mkConst ``Val)) e) (← mkEq v (mkApp2 V a j))
  let a ← instantiateMVars a
  let h1 ← show' (← ltE (mkApp μ a) k) `measure
  let h2 ← show' (mkApp r a) `condition
  g.assign (mkAppN (mkConst ``Again.intro) #[v, m, α, r, μ, V, M, ← instantiateMVars k, a, j, h1, h2, h3, h4])
  replaceMainGoal (← goals.get).toList

/-- Takes the state of a turn apart. -/
macro "edge_turn " a:rcasesPat h:rcasesPat : tactic => do
  let a' ← `(rintroPat| $a:rcasesPat)
  `(tactic| (rintro $a' j hr; (try dsimp only at hr ⊢); rcases hr with $h))

end Tac
end NistP.Edge
