import NistP.Edge.Layers
import NistP.Edge.Attr
/-!
# Solvers for the side conditions of `edge`: arithmetic, values, memory

Nothing here is trusted: the solvers make proofs.
-/
namespace NistP.Edge.Tac
open Lean Meta Elab

structure Region where
  (mem ptr len cells prf : Expr)

structure Ctx where
  facts : Array Expr := #[]
  regions : Array Region := #[]
  opened : Array (Expr × Expr × Expr) := #[]
  aligned : Array (Expr × Expr) := #[]
  extents : Array (Expr × Expr × Expr × Expr) := #[]
  bufs : Array (Expr × Expr × Expr × Expr) := #[]
  clears : Array Expr := #[]
  lenS : Simp.Context
  valS : Simp.Context
  procs : Simp.SimprocsArray
  cache : IO.Ref (Std.HashMap (Expr × Name) (Option Expr))
  spent : IO.Ref (Nat × Nat)

abbrev E := ReaderT Ctx MetaM

def attempt {α : Type} (x : E (Option α)) : E (Option α) := do
  let s ← Meta.saveState
  try
    let r ← x
    if r.isNone then s.restore
    pure r
  catch _ => s.restore; pure none

def lit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?
def hint (prf ty : Expr) : MetaM Expr := mkExpectedTypeHint prf ty
def reflAt (a b : Expr) : MetaM Expr := do hint (← mkEqRefl b) (← mkEq a b)
def nat := mkConst ``Nat
def ltE (a b : Expr) : MetaM Expr := mkAppM ``LT.lt #[a, b]
def leE (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]
def addE (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]
def neE (a b : Expr) : MetaM Expr := mkAppM ``Ne #[a, b]
def sizeE (m : Expr) : Expr := mkApp2 (mkConst ``Array.size [0]) (mkConst ``Block) m
def lenE (l : Expr) : MetaM Expr := mkAppM ``List.length #[l]
def ptrParts (p : Expr) : Array Expr :=
  if p.isAppOfArity ``Ptr.mk 4 then p.getAppArgs
  else #[``Ptr.blk, ``Ptr.lo, ``Ptr.hi, ``Ptr.off].map fun f => mkApp (mkConst f) p
partial def listElems (l : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  let l := l.consumeMData
  if l.isAppOfArity ``List.cons 3 then listElems l.appArg! (acc.push l.appFn!.appArg!)
  else if l.isAppOfArity ``List.nil 1 then some acc else none
def arrayElems (v : Expr) : Option (Array Expr) :=
  let v := v.consumeMData
  if v.isAppOfArity ``List.toArray 2 || v.isAppOfArity ``Array.mk 2 then listElems v.appArg! else none
def valList (l : Array Expr) : MetaM Expr := mkListLit (mkConst ``Val) l.toList
def valArray (l : Array Expr) : MetaM Expr := do pure (mkApp2 (mkConst ``List.toArray [0]) (mkConst ``Val) (← valList l))

partial def arithType (t : Expr) : Bool :=
  let t := t.consumeMData
  let num (a : Expr) := a.isConstOf ``Nat || a.isConstOf ``Int
  match t.getAppFnArgs with
  | (``Eq, #[a, _, _]) | (``Ne, #[a, _, _]) | (``LT.lt, #[a, _, _, _]) | (``LE.le, #[a, _, _, _]) | (``GT.gt, #[a, _, _, _])
  | (``GE.ge, #[a, _, _, _]) | (``Dvd.dvd, #[a, _, _, _]) => num a
  | (``And, #[a, b]) => arithType a || arithType b
  | (``Or, #[a, b]) | (``Iff, #[a, b]) => arithType a && arithType b
  | (``Not, #[a]) => arithType a
  | _ => false

def localArith : MetaM (List Expr) := do
  let mut r := []
  for d in ← getLCtx do
    if !d.isImplementationDetail && arithType (← instantiateMVars d.type) then r := d.toExpr :: r
  pure r

/-- Lengths and sizes are rewritten from the outside, and what is left of them is not entered. -/
def lenSimp (e : Expr) : E Simp.Result := do
  let c ← read
  let m := Simp.mkDefaultMethodsCore c.procs
  let pre : Simp.Simproc := fun e => do
    let r ← m.pre e
    if let .continue none := r then
      if [``List.length, ``Array.size, ``UInt8.toNat, ``UInt64.toNat, ``unle].any e.isAppOf && e.hasFVar then return .done { expr := e }
    pure r
  pure (← Simp.main e c.lenS (methods := { m with pre })).1

def omegaOn (p : Expr) (more : List Expr) : E (Option Expr) := do
 let t ← IO.monoMsNow
 let r ← attempt do
  let g ← mkFreshExprMVar p
  let some g' ← g.mvarId!.falseOrByContra | return some (← instantiateMVars g)
  let seen := (collectFVars {} p).fvarSet
  -- a fact with cases is taken only if it speaks of the variables of the goal
  let fit (all : Bool) (seen : FVarIdSet) (h : Expr) : MetaM Bool := do
    let t := (← instantiateMVars (← inferType h)).consumeMData
    let some u := (if t.isAppOfArity ``Or 2 then some (if all then t.appFn!.appArg! else t)
      else if t.isAppOfArity ``Not 1 && t.appArg!.isAppOfArity ``And 2 then some t else none) | return true
    let l := (collectFVars {} u).fvarIds
    pure (if all then l.all seen.contains else l.any seen.contains)
  let hyps ← localArith
  let mut near := seen
  for h in hyps do
    let l := (collectFVars {} (← instantiateMVars (← inferType h))).fvarIds
    if l.any seen.contains then near := l.foldl (·.insert ·) near
  let own ← hyps.filterM (fit false near ·)
  -- a known length has been put in for the term
  let types ← own.mapM fun h => do instantiateMVars (← inferType h)
  let own := (own.zip types).filterMap fun (h, t) => match t.eq? with
    | some (_, a, _) => if a.isAppOf ``List.length && (p :: types.filter (· != t)).all (fun u => (u.find? (· == a)).isNone) then none else some h
    | none => some h
  let derived ← (← read).facts.toList.filterM (fit true seen ·)
  let outer ← getLCtx
  let goal := (← g'.withContext (getLocalHyps : MetaM _)).toList.filter fun h => !outer.contains h.fvarId!
  g'.withContext do Tactic.Omega.omega (goal ++ own ++ derived ++ more) g'
  pure (some (← instantiateMVars g))
 let t' ← IO.monoMsNow
 (← read).spent.modify fun (n, s) => (n + 1, s + (t' - t))
 pure r

def lt2 (a : Expr) (k : Nat) : Expr := mkApp2 (mkConst ``Ar.Lt2) a (mkNatLit k)
def leLit (a b : Nat) : MetaM Expr := do mkDecideProof (← leE (mkNatLit a) (mkNatLit b))
def widen (a h : Expr) (j k : Nat) : MetaM Expr :=
  if j == k then pure h else do pure (mkAppN (mkConst ``Ar.Lt2.mono) #[a, mkNatLit k, mkNatLit j, h, ← leLit j k])

/-- A `k` with a proof of `e < 2 ^ k`. -/
partial def bound (e : Expr) : E (Option (Nat × Expr)) := do
  let e := e.consumeMData
  if let some n := lit? e then
    let k := if n == 0 then 0 else n.log2 + 1
    return some (k, ← hint (← mkDecideProof (← ltE e (mkNatLit (2 ^ k)))) (lt2 e k))
  let both (c : Name) (a b : Expr) (pre : Array Expr := #[]) (up := 0) : E (Option (Nat × Expr)) := do
    let some (j, h) ← bound a | return none
    let some (k, h') ← bound b | return none
    let m := max j k
    pure (some (m + up, ← hint (← mkAppM c (pre ++ #[← widen a h j m, ← widen b h' k m])) (lt2 e (m + up))))
  let left (c : Name) (a b : Expr) : E (Option (Nat × Expr)) := do
    let some (j, h) ← bound a | return none
    pure (some (j, ← mkAppM c #[b, h]))
  let leaf : E (Option (Nat × Expr)) := do
    for k in [1, 8, 16, 32, 64] do
      if let some h ← omegaOn (← ltE e (mkNatLit (2 ^ k))) [] then return some (k, ← hint h (lt2 e k))
    pure none
  let orLeaf (x : E (Option (Nat × Expr))) : E (Option (Nat × Expr)) := do match ← x with | some r => pure (some r) | none => leaf
  match e.getAppFnArgs with
  | (``HOr.hOr, #[_, _, _, _, a, b]) => orLeaf (both ``Ar.Lt2.or a b)
  | (``HXor.hXor, #[_, _, _, _, a, b]) => orLeaf (both ``Ar.Lt2.xor a b)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => orLeaf (both ``Ar.Lt2.add a b (up := 1))
  | (``ite, #[_, p, _, a, b]) => orLeaf (both ``Ar.Lt2.ite a b #[p])
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) =>
    match ← bound a, ← bound b with
    | some (j, h), some (k, h') => if j ≤ k then pure (some (j, ← mkAppM ``Ar.Lt2.and_left #[b, h])) else pure (some (k, ← mkAppM ``Ar.Lt2.and_right #[a, h']))
    | some (j, h), none => pure (some (j, ← mkAppM ``Ar.Lt2.and_left #[b, h]))
    | none, some (k, h') => pure (some (k, ← mkAppM ``Ar.Lt2.and_right #[a, h']))
    | none, none => pure none
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) =>
    let some (j, h) ← bound a | leaf
    match lit? b with
    | some s =>
      let k := j - s
      pure (some (k, mkAppN (mkConst ``Ar.Lt2.shr_lit) #[a, mkNatLit k, b, ← hint (← widen a h j (k + s)) (mkApp2 (mkConst ``Ar.Lt2) a (← addE (mkNatLit k) b))]))
    | none => pure (some (j, ← mkAppM ``Ar.Lt2.shr #[b, h]))
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) =>
    let some (j, h) ← bound a | leaf
    for s in (match lit? b with | some s => [s] | none => [7, 8, 24, 31, 56, 63]) do
      if let some hb ← omegaOn (← leE b (mkNatLit s)) [] then return some (j + s, ← hint (← mkAppM ``Ar.Lt2.shl #[h, hb]) (lt2 e (j + s)))
    pure none
  | (``HMul.hMul, #[_, _, _, _, a, b]) => orLeaf do
    let some (j, h) ← bound a | return none
    let some (k, h') ← bound b | return none
    pure (some (j + k, ← hint (← mkAppM ``Ar.Lt2.mul #[h, h']) (lt2 e (j + k))))
  | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    let some n := lit? b | leaf
    if n == 0 then return none
    let k := if n == 1 then 0 else (n - 1).log2 + 1
    pure (some (k, mkAppN (mkConst ``Ar.Lt2.mod) #[b, mkNatLit k, a, ← mkDecideProof (← ltE (mkNatLit 0) b),
      ← mkDecideProof (← leE b (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]))]))
  | (``HSub.hSub, #[_, _, _, _, a, b]) => orLeaf (left ``Ar.Lt2.sub a b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => orLeaf (left ``Ar.Lt2.div a b)
  | (``UInt8.toNat, #[x]) => pure (some (8, mkApp (mkConst ``Ar.Lt2.u8) x))
  | (``UInt32.toNat, #[x]) => pure (some (32, mkApp (mkConst ``Ar.Lt2.u32) x))
  | (``UInt64.toNat, #[x]) => pure (some (64, mkApp (mkConst ``Ar.Lt2.u64) x))
  | (``Bool.toNat, #[x]) => pure (some (1, mkApp (mkConst ``Ar.Lt2.bool) x))
  | _ => leaf

/-- The terms inside `e` of which linear arithmetic knows no bound. -/
partial def atoms (e : Expr) (acc : Array Expr) : Array Expr :=
  let e := e.consumeMData
  if e.hasLooseBVars then acc else
  match e.getAppFnArgs with
  | (``HOr.hOr, #[t, _, _, _, _, _]) | (``HXor.hXor, #[t, _, _, _, _, _]) | (``HAnd.hAnd, #[t, _, _, _, _, _]) =>
    if t.isConstOf ``Nat && !acc.contains e then acc.push e else acc
  | (``UInt8.toNat, _) | (``UInt32.toNat, _) | (``UInt64.toNat, _) | (``Bool.toNat, _) => if acc.contains e then acc else acc.push e
  | (``HShiftRight.hShiftRight, #[t, _, _, _, a, b]) | (``HShiftLeft.hShiftLeft, #[t, _, _, _, a, b]) | (``HMul.hMul, #[t, _, _, _, a, b]) =>
    if !t.isConstOf ``Nat then acc else if (lit? b).isSome then atoms a acc
    else if (lit? a).isSome && e.isAppOf ``HMul.hMul then atoms b acc else if acc.contains e then acc else acc.push e
  | (``HDiv.hDiv, #[t, _, _, _, a, b]) =>
    if (lit? b).isSome then atoms a acc else if t.isConstOf ``Nat && !acc.contains e then acc.push e else acc
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b])
  | (``HMod.hMod, #[_, _, _, _, a, b]) | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b])
  | (``GE.ge, #[_, _, a, b]) | (``Eq, #[_, a, b]) | (``Ne, #[_, a, b]) | (``And, #[a, b]) | (``Or, #[a, b])
  | (``Min.min, #[_, _, a, b]) | (``Max.max, #[_, _, a, b]) => atoms b (atoms a acc)
  | (``ite, #[t, p, _, a, b]) => atoms b (atoms a (atoms p (if t.isConstOf ``Nat && !acc.contains e then acc.push e else acc)))
  | (``Not, #[a]) => atoms a acc
  | _ => acc

def arithNew (p : Expr) : E (Option Expr) := do
  let r ← lenSimp p
  let back (h : Expr) : MetaM Expr := match r.proof? with | some e => mkEqMPR e h | none => hint h p
  if r.expr.isConstOf ``True then return some (← back (mkConst ``True.intro))
  if r.expr.isConstOf ``False then return none
  let mut more := []
  for a in atoms r.expr #[] do
    if a.isAppOfArity ``ite 5 then
      if arithType a.getAppArgs[1]! then more := mkAppN (mkConst ``Ar.ite_cases) (a.getAppArgs.extract 1) :: more
    else if let some (k, h) ← bound a then more := (← hint h (← ltE a (mkNatLit (2 ^ k)))) :: more
  match ← omegaOn r.expr more with
  | some h => pure (some (← back h))
  | none => pure none

def arith (p : Expr) : E (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasExprMVar then return none
  if !arithType p then
    let d ← attempt do
      let some d ← findLocalDeclWithType? p | pure none
      pure (some (mkFVar d))
    if d.isSome then return d
  let key := (p, ((← getLCtx).lastDecl.map (·.fvarId.name)).getD .anonymous)
  if let some r := (← (← read).cache.get)[key]? then return r
  let r ← arithNew p
  (← read).cache.modify (·.insert key r)
  pure r

/-- A sum of multiples of terms and a constant, with differences read as those of integers. -/
partial def linear (e : Expr) (k : Int) (acc : Array (Expr × Int) × Int) : Array (Expr × Int) × Int :=
  let atom := match acc.1.findIdx? (·.1 == e) with
    | some i => (acc.1.modify i fun x => (x.1, x.2 + k), acc.2)
    | none => (acc.1.push (e, k), acc.2)
  if let some n := lit? e then (acc.1, acc.2 + k * n) else
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => linear b k (linear a k acc)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => linear b (-k) (linear a k acc)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => match lit? a, lit? b with
    | some n, _ => linear b (k * n) acc
    | _, some n => linear a (k * n) acc
    | _, _ => atom
  | _ => atom

/-- A difference that is a sum, or in which a term cancels. -/
def cancel (c : Ctx) : Simp.Simproc := fun e => do
  let (``HSub.hSub, #[t, _, _, _, _, _]) := e.getAppFnArgs | return .continue
  unless t.isConstOf ``Nat && !e.hasLooseBVars do return .continue
  let a := linear e 1 (#[], 0)
  let part (sign : Int) : MetaM Expr := do
    let mut l := []
    for (u, k) in a.1 do
      if sign * k > 0 then l := (← if sign * k == 1 then pure u else mkAppM ``HMul.hMul #[u, mkNatLit k.natAbs]) :: l
    if sign * a.2 > 0 || l.isEmpty then l := mkNatLit (sign * a.2).toNat :: l
    l.tail.foldlM (fun s u => addE u s) l.head!
  let sum := 0 ≤ a.2 && a.1.all (0 ≤ ·.2)
  unless sum || a.1.any (·.2 == 0) do return .continue
  let r ← if sum then part 1 else mkAppM ``HSub.hSub #[← part 1, ← part (-1)]
  let some h ← (arith (← mkEq e r)).run c | return .continue
  pure (.done { expr := r, proof? := some h })

def valSimp (e : Expr) : E Simp.Result := do
  let c ← read
  let m := Simp.mkMethods c.procs (fun p => do (arith p).run c) false
  pure (← Simp.main (← instantiateMVars e) c.valS (methods := { m with post := m.post >> cancel c })).1
/-- The normal form and a proof that `e` equals it. -/
def norm (e : Expr) : E (Expr × Expr) := do let r ← valSimp e; pure (r.expr, ← match r.proof? with | some p => pure p | none => reflAt e r.expr)
def normLen (e : Expr) : E (Expr × Expr) := do let r ← lenSimp e; pure (r.expr, ← match r.proof? with | some p => pure p | none => reflAt e r.expr)

def tyBits (t : Expr) : MetaM Nat := do
  let some n ← evalNat (← whnf (mkApp (mkConst ``Ty.bits) t)) | throwError "not a type: {t}"
  pure n
def tyVal (t : Expr) : MetaM Ty := do
  let b (f : Name) : MetaM Bool := do pure ((← whnf (mkApp (mkConst f) t)).isConstOf ``Bool.true)
  pure ⟨← tyBits t, ← b ``Ty.signed, ← b ``Ty.wraps⟩
def intLit (e : Expr) : MetaM (Option Int) := do
  match (← whnf e).getAppFnArgs with
  | (``Int.ofNat, #[n]) => pure ((← evalNat n).map Int.ofNat)
  | (``Int.negSucc, #[n]) => pure ((← evalNat n).map Int.negSucc)
  | _ => pure none

def premise (t : Expr) : E (Option Expr) := do
  let fix (x : Expr) (n : Nat) : E (Option Expr) := do
    unless ← isDefEq x (mkNatLit n) do return none
    let t ← instantiateMVars t
    let u ← whnfR (← unfoldDefinition t)
    pure (some (← hint (← mkEqRefl u.appArg!) t))
  match t.getAppFnArgs with
  | (``Pow, #[ty, n]) => fix n (2 ^ (← tyBits ty))
  | (``Bits, #[ty, n]) => fix n (← tyBits ty)
  | (``Up, #[z, n]) => match ← intLit z with | some (.ofNat k) => fix n k | _ => pure none
  | (``Down, #[z, n]) => match ← intLit z with | some (.negSucc k) => fix n (k + 1) | _ => pure none
  | (``Eq, #[ty, a, b]) =>
    if ty.isConstOf ``Bool then (do if (← whnf a) == b then pure (some (← reflAt a b)) else pure none) else arith t
  | _ => arith t

/-- The right side of the first of the equations that applies to `lhs`, with its proof. -/
def tryLemmas (lhs : Expr) (names : List Name) : E (Option (Expr × Expr)) := do
  for n in names do
    let r ← attempt do
      let c ← mkConstWithFreshMVarLevels n
      let (xs, _, ty) ← forallMetaTelescope (← inferType c)
      let some (_, l, r) := ty.eq? | return none
      unless ← withReducible (isDefEq l lhs) do return none
      for x in xs do
        let t ← instantiateMVars (← inferType x)
        if !(← x.mvarId!.isAssigned) && (← isProp t) then
          let some h ← premise t | return none
          x.mvarId!.assign h
      pure (some (← instantiateMVars r, ← instantiateMVars (mkAppN c xs)))
    if r.isSome then return r
  pure none

/-! ## Memory -/

def ands (l : List Expr) : Expr := match l with | [] => mkConst ``True | [a] => a | a :: r => mkAnd a (ands r)
def ors (l : List Expr) : Expr := match l with | [] => mkConst ``False | [a] => a | a :: r => mkOr a (ors r)
def must' {α : Type} (x : E (Option α)) (msg : MessageData) : E α := do
  match ← x with | some a => pure a | none => throwError msg
def app (n : Name) (given : Array (Option Expr)) (rest : Array Expr) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels n
  let (xs, bs, _) ← forallMetaTelescope (← inferType c)
  let mut k := 0
  let mut used := #[]
  for (x, b) in xs.zip bs do
    if b.isExplicit then
      if k ≥ rest.size then break
      unless ← isDefEq (← inferType x) (← inferType rest[k]!) do throwError "{n}: {← inferType rest[k]!} is not {← inferType x}"
      x.mvarId!.assign rest[k]!; k := k + 1
    else if let some (some g) := given[used.size]? then discard (isDefEq x g)
    used := used.push x
  instantiateMVars (mkAppN c used)
/-- The lemma `n` for the goal `t`, with its explicit premises made by `f` from their types. -/
def via (n : Name) (t : Expr) (f : Nat → Expr → E (Option Expr)) : E (Option Expr) := attempt do
  let c ← mkConstWithFreshMVarLevels n
  let (xs, bs, r) ← forallMetaTelescope (← inferType c)
  unless ← withReducible (isDefEq r t) do return none
  let mut k := 0
  for (x, b) in xs.zip bs do
    if b.isExplicit then
      if !(← x.mvarId!.isAssigned) then
        let some h ← f k (← instantiateMVars (← inferType x)) | return none
        unless ← isDefEq (← inferType x) (← inferType h) do return none
        x.mvarId!.assign h
      k := k + 1
  pure (some (← instantiateMVars (mkAppN c xs)))

inductive Layer | push (m blk : Expr) | write (m q c : Expr) | base
def layer (m : Expr) : Layer :=
  match m.consumeMData.getAppFnArgs with
  | (``Array.push, #[_, a, b]) => .push a b
  | (``Mem.write, #[a, q, c]) => .write a q c
  | _ => .base
def cellsOf (blk : Expr) : Option Expr := do
  guard (blk.isAppOfArity ``Block.mk 4)
  let c := blk.getAppArgs[0]!
  guard (c.isAppOfArity ``List.toArray 2)
  pure c.appArg!
/-- The layers, with abbreviations unfolded. -/
partial def openMem (m : Expr) : MetaM Expr := do
  let m ← whnfR m
  match layer m with
  | .push a b => pure (mkApp2 m.appFn!.appFn! (← openMem a) b)
  | .write a q c => pure (mkApp3 (mkConst ``Mem.write) (← openMem a) q c)
  | .base => pure m
/-- Is `b` the block that was born on top of `m`? -/
def newest (b m : Expr) : E (Bool × Expr) := do
  if let some h ← arith (← neE b (sizeE m)) then return (false, h)
  if let some h ← arith (← mkEq b (sizeE m)) then return (true, h)
  throwError "cannot tell whether block {b} is the newest above{indentExpr m}"

partial def extentOf (m b : Expr) : E (Expr × Expr) := do
  let e := mkApp2 (mkConst ``Mem.extent) m b
  for (m', b', v, h) in (← read).extents do if m' == m && b' == b then return (v, h)
  match layer m with
  | .push m0 blk =>
    let (new, h) ← newest b m0
    if new then
      let some c := cellsOf blk | throwError "block {blk}"
      let (n, hn) ← normLen (← lenE c)
      let a := blk.getAppArgs
      pure (n, ← mkEqTrans (mkAppN (mkConst ``Ly.extent_eq) #[m0, b, a[2]!, c, a[1]!, a[3]!, h]) hn)
    else
      let (v, hv) ← extentOf m0 b
      pure (v, ← mkEqTrans (mkAppN (mkConst ``Ly.extent_ne) #[m0, b, blk, h]) hv)
  | .write m0 q c =>
    let (v, hv) ← extentOf m0 b
    pure (v, ← mkEqTrans (mkAppN (mkConst ``Mem.extent_write) #[m0, q, c, b]) hv)
  | .base => pure (e, ← mkEqRefl e)

partial def openedOf (m b : Expr) : E (Option Expr) := do
  for (m', b', h) in (← read).opened do
    if m' == m then
      if b' == b then return some h
      if let some e ← arith (← mkEq b b') then return some (← mkAppM ``Ly.opened_at #[h, e])
  match layer m with
  | .push m0 blk =>
    let (new, h) ← newest b m0
    if new then
      let some c := cellsOf blk | return none
      let a := blk.getAppArgs
      pure (some (mkAppN (mkConst ``Ly.opened_eq) #[m0, b, a[2]!, c, a[3]!, h]))
    else pure ((← openedOf m0 b).map fun k => mkAppN (mkConst ``Ly.opened_ne) #[m0, b, blk, h, k])
  | .write m0 q c => pure ((← openedOf m0 b).map fun k => mkAppN (mkConst ``Ly.opened_write) #[m0, b, q, c, k])
  | .base => pure none

partial def alignedOf (m b o al : Expr) : E (Option Expr) := do
  let t ← mkEq (mkAppN (mkConst ``Mem.aligned) #[m, b, o, al]) (mkConst ``Bool.true)
  for (m', h) in (← read).aligned do
    if m' == m then
      if let some r ← via ``Ly.aligned_at t (fun k u => if k == 0 then pure (some h) else arith u) then return some r
  match layer m with
  | .push m0 _ =>
    let (new, h) ← newest b m0
    if new then via ``Ly.aligned_eq t fun k u => if k == 0 then pure (some h) else arith u
    else via ``Ly.aligned_ne t fun k _ => if k == 0 then pure (some h) else alignedOf m0 b o al
  | .write m0 _ _ => via ``Ly.aligned_write t fun _ _ => alignedOf m0 b o al
  | .base => pure none

def okOf (m p n al : Expr) : E (Option Expr) := attempt do
  let #[b, lo, hi, off] := ptrParts p | return none
  let some h1 ← arith (← ltE b (sizeE m)) | return none
  let (e, he) ← extentOf m b
  let some h ← arith (ands [← leE lo off, ← leE (← addE off n) hi, ← leE hi e]) | return none
  let some ha ← if lit? al == some 1 then pure (some (mkAppN (mkConst ``Mem.aligned_one) #[m, b, off, h1])) else alignedOf m b off al
    | return none
  let r := mkAppN (mkConst ``Ly.ok_intro) #[m, b, lo, hi, off, n, al, e, h1, ← mkAppM ``Nat.le_of_eq #[← mkEqSymm he], h, ha]
  pure (some (← hint r (← mkEq (mkAppN (mkConst ``Mem.ok) #[m, p, n, al]) (mkConst ``Bool.true))))

def blkE (p : Expr) := mkApp (mkConst ``Ptr.blk) p
def offE (p : Expr) := mkApp (mkConst ``Ptr.off) p
def apartE (p n q k : Expr) : MetaM Expr := do
  pure (ors [← neE (blkE p) (blkE q), ← leE (← addE (offE p) n) (offE q), ← leE (← addE (offE q) k) (offE p)])
def withinE (p n q k : Expr) : MetaM Expr := do
  pure (ands [← mkEq (blkE p) (blkE q), ← leE (offE q) (offE p), ← leE (← addE (offE p) n) (← addE (offE q) k)])
def fits (m q c : Expr) : E (Option Expr) := do
  let (e, he) ← extentOf m (ptrParts q)[0]!
  let some h ← arith (← leE (← addE (offE q) (← lenE c)) e) | return none
  pure (some (← hint (← mkAppM ``Nat.le_trans #[h, ← mkAppM ``Nat.le_of_eq #[← mkEqSymm he]])
    (← leE (← addE (offE q) (← lenE c)) (mkApp2 (mkConst ``Mem.extent) m (blkE q)))))

partial def readRaw (m p n : Expr) : E (Expr × Expr) := do
  let rhs (h : Expr) : E (Expr × Expr) := do pure ((← instantiateMVars (← inferType h)).appArg!, h)
  for r in (← read).regions do
    if r.mem == m then
      if let some h ← arith (← withinE p n r.ptr r.len) then
        return ← rhs (mkAppN (mkConst ``Ly.read_fact) #[m, n, p, r.ptr, r.cells, r.len, r.prf, h])
  match layer m with
  | .push m0 blk =>
    let (new, h) ← newest (blkE p) m0
    if new then
      let some c := cellsOf blk | throwError "block {blk}"
      let k ← must' (arith (← leE (← addE (offE p) n) (← lenE c))) m!"a read may pass the end of{indentExpr c}"
      let a := blk.getAppArgs
      rhs (mkAppN (mkConst ``Ly.read_eq) #[m0, n, a[2]!, p, c, a[1]!, a[3]!, h, k])
    else
      let (c, e) ← readRaw m0 p n
      pure (c, mkAppN (mkConst ``Ly.read_ne) #[m0, n, p, c, blk, h, e])
  | .write m0 q l =>
    if let some h ← arith (← apartE p n q (← lenE l)) then
      let (c, e) ← readRaw m0 p n
      return (c, mkAppN (mkConst ``Ly.read_apart) #[m0, n, p, q, l, c, h, e])
    if let some h ← arith (← withinE p n q (← lenE l)) then
      if let some k ← fits m0 q l then return ← rhs (mkAppN (mkConst ``Ly.read_within) #[m0, n, p, q, l, h, k])
    throwError "a read of {n} bytes at {p} is neither apart from nor within the write of{indentExpr l}\nat {q}"
  | .base => let e := mkAppN (mkConst ``Mem.read) #[m, p, n]; pure (e, ← mkEqRefl e)

def readMem (m p n : Expr) : E (Expr × Expr) := do
  if let some h ← arith (← mkEq n (mkNatLit 0)) then
    return (← mkListLit (mkConst ``Cell) [], mkAppN (mkConst ``Ly.read_none) #[m, n, p, h])
  let (c, e) ← readRaw m p n
  let (c', e') ← norm c
  pure (c', ← mkEqTrans e e')

/-- The write, taken into a block or an earlier write if there is one that holds it. -/
partial def sink (m p l : Expr) : E (Bool × Expr × Expr) := do
  let top : E (Bool × Expr × Expr) := do let e := mkAppN (mkConst ``Mem.write) #[m, p, l]; pure (false, e, ← mkEqRefl e)
  let cell := mkConst ``Cell
  let splice (c o : Expr) := norm (mkAppN (mkConst ``splice) #[cell, c, o, l])
  match layer m with
  | .push m0 blk =>
    let (new, h) ← newest (blkE p) m0
    if new then
      let some c := cellsOf blk | throwError "block {blk}"
      let k ← must' (arith (← leE (← addE (offE p) (← lenE l)) (← lenE c))) m!"a write may pass the end of{indentExpr c}"
      let (c', e) ← splice c (offE p)
      let a := blk.getAppArgs
      let r := mkAppN (mkConst ``Ly.write_eq) #[m0, a[2]!, p, l, c, a[1]!, a[3]!, c', h, k, e]
      pure (true, (← inferType r).appArg!, r)
    else
      let (_, m', e) ← sink m0 p l
      pure (true, mkApp3 (mkConst ``Array.push [0]) (mkConst ``Block) m' blk, mkAppN (mkConst ``Ly.write_ne) #[m0, m', p, l, blk, h, e])
  | .write m0 q c =>
    if let some h ← arith (← apartE p (← lenE l) q (← lenE c)) then
      let (merged, m', e) ← sink m0 p l
      if !merged || m'.isAppOf ``Array.push then
        for (n, a, b, x, y) in [(``Ly.write_after, p, q, c, l), (``Ly.write_before, q, p, l, c)] do
          if let some k ← arith (mkAnd (← mkEq (blkE a) (blkE b)) (← mkEq (offE a) (← addE (offE b) (← lenE x)))) then
            let (j, ej) ← norm (← mkAppM ``HAppend.hAppend #[x, y])
            let r ← mkEqTrans (mkAppN (mkConst n) #[m0, p, q, l, c, k]) (← mkCongrArg (mkApp2 (mkConst ``Mem.write) m0 b) ej)
            let (_, m'', e') ← sink m0 b j
            return (true, m'', ← mkEqTrans r e')
        return ← top
      return (true, mkAppN (mkConst ``Mem.write) #[m', q, c], mkAppN (mkConst ``Ly.write_past) #[m0, m', p, q, l, c, h, e])
    if let some h ← arith (← withinE p (← lenE l) q (← lenE c)) then
      if let some k ← fits m0 q c then
        let (c', e) ← splice c (← mkAppM ``HSub.hSub #[offE p, offE q])
        return (true, mkAppN (mkConst ``Mem.write) #[m0, q, c'], mkAppN (mkConst ``Ly.write_within) #[m0, p, q, l, c, c', h, k, e])
    if let some h ← arith (← withinE q (← lenE c) p (← lenE l)) then
      let (_, m', e) ← sink m0 p l
      return (true, m', mkAppN (mkConst ``Ly.write_over) #[m0, m', p, q, l, c, h, e])
    top
  | .base => top

partial def shrinkTo (m k : Expr) : E (Expr × Expr) := do
  for d in ← getLCtx do
    if let some (_, a, b) := (← instantiateMVars d.type).eq? then
      if a.isAppOfArity ``Array.shrink 3 && a.getAppArgs[1]! == m && a.getAppArgs[2]! == k then return (b, d.toExpr)
  if let .push m0 blk := layer m then
    if let some h ← arith (← leE k (sizeE m0)) then
      let (m', e) ← shrinkTo m0 k
      return (m', mkAppN (mkConst ``Ly.shrink_push) #[m0, m', blk, k, h, e])
  let h ← must' (arith (← leE (sizeE m) k)) m!"cannot end the objects from {k} on in{indentExpr m}"
  pure (m, mkAppN (mkConst ``Ly.shrink_none) #[m, k, h])

/-- `m` is in normal form below `stop`. -/
partial def normMem (m : Expr) (stop : Option Expr) : E (Expr × Expr) := do
  if stop == some m then return (m, ← mkEqRefl m)
  if m.isAppOfArity ``Array.shrink 3 then
    let (m1, e1) ← normMem m.getAppArgs[1]! stop
    let (m2, e2) ← shrinkTo m1 m.getAppArgs[2]!
    let f ← withLocalDeclD `a (mkConst ``Mem) fun a => mkLambdaFVars #[a] (mkApp3 (mkConst ``Array.shrink [0]) (mkConst ``Block) a m.getAppArgs[2]!)
    return (m2, ← mkEqTrans (← mkCongrArg f e1) e2)
  match layer m with
  | .write m0 p l =>
    let (m1, e1) ← normMem m0 stop
    let (l', el) ← norm l
    let p' := (← lenSimp p).expr
    let e0 ← hint (← mkCongr (← mkCongrArg (← withLocalDeclD `a (mkConst ``Mem) fun a => mkLambdaFVars #[a] (mkApp2 (mkConst ``Mem.write) a p)) e1) el)
      (← mkEq m (mkAppN (mkConst ``Mem.write) #[m1, p, l']))
    if l'.isAppOf ``List.nil then return (m1, ← mkEqTrans e0 (mkApp2 (mkConst ``Mem.write_nil) m1 p))
    let p := if p'.isAppOf ``Ptr.mk && (← withReducible (isDefEq p p')) then p' else p
    let (_, m2, e2) ← sink m1 p l'
    pure (m2, ← mkEqTrans e0 e2)
  | _ => pure (m, ← mkEqRefl m)

/-! ## Side conditions -/

def assumed (t : Expr) : E (Option Expr) := attempt do
  let some h ← withReducible (findLocalDeclWithType? t) | return none
  pure (some (mkFVar h))

partial def isSet (w : Expr) : E (Option Expr) := do
  let t ← neE w (mkConst ``Val.unset)
  if w.isAppOf ``Val.int || w.isAppOf ``Val.ptr || w.isAppOf ``Val.fn then
    return some (← withLocalDeclD `h (← mkEq w (mkConst ``Val.unset)) fun h => do hint (← mkLambdaFVars #[h] (← mkNoConfusion (mkConst ``False) h)) t)
  for (_, v, _, h) in (← read).bufs do if v == w then return some (← mkAppM ``Ly.buf_set #[h])
  if w.isAppOfArity ``ite 5 then return ← via ``Ly.ite_set t fun _ u => isSet u.appFn!.appArg!
  assumed t

def beforeOf (v b : Expr) : E (Option Expr) := do
  let t ← mkEq (mkApp2 (mkConst ``Val.before) b v) (mkConst ``Bool.true)
  if v.isAppOf ``Val.int || v.isAppOf ``Val.fn || v.isConstOf ``Val.unset then return some (← hint (← mkEqRefl (mkConst ``Bool.true)) t)
  if v.isAppOf ``Val.ptr then return ← via ``before_ptr t fun _ u => arith u
  for (m, v', _, h) in (← read).bufs do
    if v' == v then if let some k ← arith (← leE (sizeE m) b) then return some (← mkAppM ``Ly.buf_before #[h, k])
  assumed t

def listEq (a b : Expr) : E (Option Expr) := attempt do
  if ← withReducible (isDefEq a b) then return some (← reflAt a b)
  let (a', ea) ← norm a
  let (b', eb) ← norm b
  if ← withReducible (isDefEq a' b') then return some (← mkEqTrans ea (← mkEqSymm eb))
  pure none

/-- The lengths that are known of strings that are still to be found. -/
abbrev Lengths := Array (Expr × Expr)

mutual
partial def clearOf (t : Expr) : E (Option Expr) := do
  let #[v, _, _, _] := t.getAppArgs | return none
  if v.isAppOf ``Val.int then return ← via ``Ly.clear_int t fun _ _ => pure none
  if v.isAppOf ``Val.ptr then return ← via ``Ly.clear_ptr t fun _ u => side u
  for (_, v', _, h) in (← read).bufs do
    if v' == v then if let some r ← via ``Ly.buf_clear t (fun k u => if k == 0 then pure (some h) else arith u) then return some r
  for h in (← read).clears do
    if let some r ← via ``Ly.clear_sub t (fun k u => if k == 0 then pure (some h) else arith u) then return some r
  pure none

partial def holdsOf (m p l : Expr) (lens : Lengths) : E (Option Expr) := attempt do
  let l ← instantiateMVars l
  let n ← match lens.find? (·.1 == l) with
    | some (_, n) => instantiateMVars n
    | none =>
      if !l.hasExprMVar then pure (← normLen (← lenE l)).1 else
      let some (_, n) := lens.find? (·.1 == p) | return none
      instantiateMVars n
  let n := (← normLen n).1
  let some h ← okOf m p n (mkNatLit 1) | return none
  let (c, e) ← readMem m p n
  let s ← if c.isAppOfArity ``bytes 1 then pure c.appArg! else if c.isAppOf ``List.nil then mkListLit (mkConst ``UInt8) [] else
    throwError "no bytes:{indentExpr c}"
  let some el ← listEq s l | return none
  let l ← instantiateMVars l
  let e' ← mkEqTrans (← hint e (← mkEq (mkAppN (mkConst ``Mem.read) #[m, p, n]) (mkApp (mkConst ``bytes) s))) (← mkCongrArg (mkConst ``bytes) el)
  let some en ← arith (← mkEq n (← lenE l)) | return none
  pure (some (mkAppN (mkConst ``Ly.holds_intro) #[m, n, p, l, h, e', en]))

partial def bufOf (m v l : Expr) (lens : Lengths) : E (Option Expr) := do
  let t := mkAppN (mkConst ``Mem.Buf) #[m, v, l]
  if v.isAppOf ``Val.ptr then return ← via ``Ly.buf_ptr t fun _ _ => holdsOf m v.appArg! l lens
  if v.isAppOf ``Val.int then return ← via ``Ly.buf_int t fun _ _ => pure none
  for (m', v', l', h) in (← read).bufs do
    if m' == m && v' == v then if ← isDefEq l l' then return some h
  match layer m with
  | .push m0 _ => via ``Ly.buf_push t fun _ _ => bufOf m0 v l lens
  | .write m0 _ _ => via ``Ly.buf_write t fun k u => if k == 0 then bufOf m0 v l lens else clearOf u
  | .base => pure none

partial def loadedOf (P m : Expr) : E (Option Expr) := do
  let t := mkApp2 (mkConst ``Program.Loaded) P m
  if let some h ← assumed t then return some h
  match layer m with
  | .push m0 _ => via ``Ly.loaded_push t fun _ _ => loadedOf P m0
  | .write m0 q _ => via ``Ly.loaded_write t fun k _ => if k == 0 then loadedOf P m0 else openedOf m0 (ptrParts q)[0]!
  | .base => pure none

partial def beforeAll (b l : Expr) : E (Option Expr) := do
  let t := mkApp2 (mkConst ``Before) b l
  match l.getAppFnArgs with
  | (``bytes, #[s]) => pure (some (mkApp2 (mkConst ``before_bytes) b s))
  | (``List.nil, _) => pure (some (mkApp (mkConst ``before_nil) b))
  | (``parts, #[v]) => via ``before_parts t fun _ _ => beforeOf v b
  | (``List.replicate, #[_, n, _]) => via ``before_unset t fun k _ => pure (some (if k == 0 then b else n))
  | (``HAppend.hAppend, #[_, _, _, _, x, y]) => via ``before_append t fun k _ => beforeAll b (if k == 0 then x else y)
  | _ => assumed t

/-- Equal memories; `rest` gets the equations between contents that are left. -/
partial def memEq (a b : Expr) (rest : IO.Ref (Array MVarId)) : E (Option Expr) := do
  if ← withReducible (isDefEq a b) then return some (← reflAt a b)
  let t ← mkEq a b
  let lists (u : Expr) : E (Option Expr) := do
    let some (_, x, y) := u.eq? | return none
    if let some h ← listEq x y then return some h
    let (x', ex) ← norm x
    let (y', ey) ← norm y
    if x'.isAppOfArity ``bytes 1 && y'.isAppOfArity ``bytes 1 then
      let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq x'.appArg! y'.appArg!)
      rest.modify (·.push g.mvarId!)
      return some (← mkEqTrans ex (← mkEqTrans (← mkCongrArg (mkConst ``bytes) g) (← mkEqSymm ey)))
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq x' y')
    rest.modify (·.push g.mvarId!)
    pure (some (← mkEqTrans ex (← mkEqTrans g (← mkEqSymm ey))))
  match layer a, layer b with
  | .write a0 _ _, .write b0 _ _ => via ``Ly.write_same t fun k u => if k == 0 then memEq a0 b0 rest else if k == 1 then arith u else lists u
  | .push a0 _, .push b0 _ => via ``Ly.push_same t fun k u => if k == 0 then memEq a0 b0 rest else lists u
  | _, .write .. => via ``Ly.unwritten t fun _ u => listEq u.appFn!.appArg! u.appArg!
  | _, _ => pure none

partial def memSame (a b : Expr) (rest : IO.Ref (Array MVarId)) : E (Option Expr) := attempt do
  if ← withReducible (isDefEq a b) then return some (← reflAt a b)
  let (a', ea) ← normMem (← openMem a) none
  let (b', eb) ← normMem (← openMem b) none
  let some h ← memEq a' b' rest | return none
  pure (some (← mkEqTrans ea (← mkEqTrans h (← mkEqSymm eb))))

partial def valEq (a b : Expr) : E (Option Expr) := do
  if ← withReducible (isDefEq a b) then return some (← reflAt a b)
  if a.isAppOf ``Val.int && b.isAppOf ``Val.int then
    let some h ← arith (← mkEq a.appArg! b.appArg!) | return none
    return some (← mkCongrArg (mkConst ``Val.int) h)
  if a.isAppOf ``Val.ptr && b.isAppOf ``Val.ptr then
    let (x, y) := (ptrParts a.appArg!, ptrParts b.appArg!)
    let some h ← arith (ands (← (x.zip y).toList.mapM fun (u, v) => mkEq u v)) | return none
    return some (← hint (mkAppN (mkConst ``Ly.ptr_eq) (x ++ y ++ #[h])) (← mkEq a b))
  pure none

partial def side (t : Expr) (lens : Lengths := #[]) : E (Option Expr) := attempt do
  let t := (← instantiateMVars t).consumeMData.headBeta
  match t.getAppFnArgs with
  | (``Eq, #[ty, a, b]) =>
    if ty.isConstOf ``Bool then
      match a.getAppFnArgs with
      | (``Mem.ok, #[m, p, n, al]) => okOf m p n al
      | (``Mem.room, #[m, p, n, al]) =>
        let some h ← okOf m p n al | return none
        let some k ← openedOf m (ptrParts p)[0]! | return none
        pure (some (mkAppN (mkConst ``Ly.room_intro) #[m, n, al, p, h, k]))
      | (``Mem.opened, #[m, x]) => openedOf m x
      | (``Ptr.apart, _) => via ``Ly.apart_of t fun _ u => arith u
      | (``Val.before, #[x, v]) => beforeOf v x
      | (``or, #[o, _]) => if o.isConstOf ``Bool.true then via ``Ly.over_yes t fun _ _ => pure none else via ``Ly.over_no t fun _ u => side u
      | _ => assumed t
    else if ty.isConstOf ``Nat || ty.isConstOf ``Int then
      if t.hasExprMVar then
        if ← isDefEq a b then pure (some (← reflAt a b)) else pure none
      else arith t
    else if ty.isConstOf ``Val then valEq a b
    else if a.isAppOfArity ``Mem.read 3 then
      let (c, e) ← readMem a.getAppArgs[0]! a.getAppArgs[1]! a.getAppArgs[2]!
      if b.isMVar then (if ← isDefEq b c then pure (some e) else pure none)
      else match ← listEq c b with
        | some k => pure (some (← mkEqTrans e k))
        | none => pure none
    else if ty.isConstOf ``Mem || ty.isAppOf ``Array then
      let r ← IO.mkRef #[]
      let h ← memSame a b r
      pure (if (← r.get).isEmpty then h else none)
    else if let (``Mem.read, #[m, p, n]) := a.getAppFnArgs then
      let (c, e) ← readMem m p (← normLen n).1
      let some h ← listEq c b | return none
      pure (some (← hint (← mkEqTrans e h) (← instantiateMVars t)))
    else match ← listEq a b with
      | some h => pure (some h)
      | none => assumed t
  | (``Ne, #[ty, a, _]) => if ty.isConstOf ``Val then isSet a else arith t
  | (``And, #[a, b]) =>
    let some x ← side a lens | return none
    let some y ← side b lens | return none
    pure (some (← mkAppM ``And.intro #[x, y]))
  | (``Before, #[b, l]) => beforeAll b l
  | (``Mem.Holds, #[m, p, l]) => holdsOf m p l lens
  | (``Mem.Buf, #[m, v, l]) => bufOf m v l lens
  | (``Program.Loaded, #[P, m]) => loadedOf P m
  | (``Val.clear, _) => clearOf t
  | (``True, _) => pure (some (mkConst ``True.intro))
  | _ =>
    if let some h ← stable t then return some h
    if t.hasExprMVar then assumed t else match ← assumed t with
    | some h => pure (some h)
    | none => if arithType t then arith t else pure none

/-- A property `p` of the memory, its first argument, that the lemmas `p.push` and `p.write` carry through the layers. -/
partial def stable (t : Expr) : E (Option Expr) := do
  let (.const n _, some m) := (t.getAppFn, t.getAppArgs[0]?) | return none
  let by' (s : Name) : E (Option Expr) := do if (← getEnv).contains (n ++ s) then via (n ++ s) t fun _ u => side u else pure none
  match layer m with
  | .push .. => by' `push
  | .write .. => by' `write
  | .base => pure none
end

/-! ## What the hypotheses give -/

def lenNames : List Name := [``Mem.size_write, ``Mem.size_push, ``Mem.extent_write, ``length_bytes, ``length_le, ``length_words,
  ``length_parts, ``Mem.length_read, ``List.length_append, ``List.length_cons, ``List.length_nil, ``List.length_replicate,
  ``List.length_set, ``List.length_map, ``List.length_range, ``List.length_take, ``List.length_drop, ``length_zeros, ``length_beBytes, ``Nat.add_assoc,
  ``Nat.add_zero, ``Nat.zero_add, ``Nat.one_mul, ``Nat.mul_one, ``Nat.sub_zero, ``Nat.le_refl, ``ne_eq, ``not_true_eq_false,
  ``not_false_eq_true, ``and_true, ``true_and, ``or_true, ``true_or, ``or_false, ``false_or, ``and_false, ``false_and, ``eq_self,
  ``Nat.add_left_cancel_iff, ``Nat.add_le_add_iff_left, ``Nat.add_lt_add_iff_left, ``Nat.lt_irrefl, ``Ar.toNat_ne, ``Ar.toNat_eq]
def valNames : List Name := [``Nat.mul_zero, ``Nat.zero_mul, ``Nat.sub_self, ``Nat.add_sub_cancel, ``Nat.add_sub_cancel_left,
  ``Nat.add_sub_add_left, ``Nat.shiftLeft_zero, ``Nat.shiftRight_zero, ``Nat.or_zero, ``Nat.zero_or, ``Nat.xor_zero, ``Nat.zero_xor,
  ``Nat.and_zero, ``Nat.zero_and, ``Nat.mod_eq_of_lt, ``le_one, ``ofNat_mod, ``UInt8.ofNat_toNat, ``UInt64.ofNat_toNat, ``unle_one, ``unle_le,
  ``Ar.ite_and, ``Ar.ite_or, ``Ar.ite_one, ``Ar.ite_not, ``ite_self, ``List.append_assoc, ``List.append_nil,
  ``List.nil_append, ``List.replicate_zero, ``bytes_nil, ``slice_bytes, ``splice_bytes, ``splice_nil, ``slice_cons_succ, ``slice_cons_zero,
  ``slice_read, ``length_slice_le, ``length_splice_le, ``bytes_join, ``bytes_join', ``Decidable.not_not]
/-- In the order in which they are tried. -/
def listNames : List Name := [``slice_none, ``slice_all, ``slice_words, ``slice_left, ``slice_right, ``slice_both, ``slice_replicate,
  ``slice_slice, ``slice_splice_apart, ``slice_splice_in, ``slice_one, ``splice_all, ``splice_words, ``splice_left, ``splice_right,
  ``splice_both, ``splice_replicate, ``splice_cons]

def gather (extra : Array Expr) : MetaM Ctx := do
  let own ← match ← getSimpExtension? `edge_simp with | some e => e.getTheorems | none => pure {}
  let mut base : SimpTheorems := {}
  let outer (t : Expr) : MetaM Bool := forallTelescope t fun _ t =>
    pure (t.isEq && [``List.length, ``Array.size, ``Mem.extent].any t.appFn!.appArg!.isAppOf)
  for n in lenNames do base ← base.addConst n (post := !(← outer (← getConstInfo n).type))
  for e in extra do base ← base.add (.other (← mkFreshId)) #[] e (post := !(← outer (← inferType e)))
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if let some (_, a, b) := (← instantiateMVars d.type).eq? then
        if a.isAppOf ``List.length && !b.isAppOf ``List.length && (b.find? (· == a.appArg!)).isNone && !a.appArg!.isAppOf ``HAppend.hAppend then base ← base.add (.fvar d.fvarId) #[] d.toExpr (post := false)
  let mut vals := base
  for n in valNames do vals ← vals.addConst n
  for (n, i) in listNames.zipIdx do vals ← vals.addConst n (prio := 900 - i)
  let mut lens ← (← base.addConst ``length_slice (post := false)).addConst ``length_splice (post := false)
  for t in own.post.values do
    if let .decl n .. := t.origin then if ← outer (← getConstInfo n).type then lens ← lens.addConst n (post := false)
  let cfg : Simp.Config := { failIfUnchanged := false, maxDischargeDepth := 4, implicitDefEqProofs := false }
  let mut c : Ctx := { lenS := ← Simp.mkContext cfg #[lens, own] (← getSimpCongrTheorems),
                       valS := ← Simp.mkContext cfg #[vals, own] (← getSimpCongrTheorems), procs := #[(← Simp.getSimprocs).erase ``List.reduceReplicate],
                       cache := ← IO.mkRef {}, spent := ← IO.mkRef (0, 0) }
  let fact (c : Ctx) (h : Expr) : MetaM Ctx := do
    let r ← (lenSimp (← inferType h)).run c
    pure { c with facts := c.facts.push (← match r.proof? with | some e => mkEqMP e h | none => hint h r.expr) }
  let ok (c : Ctx) (m h : Expr) : MetaM Ctx := do
    let c ← fact c (← mkAppM ``Ly.ok_facts #[h])
    pure { c with aligned := c.aligned.push (m, ← mkAppM ``Ly.ok_aligned #[h]) }
  let mut closed := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let h := d.toExpr
    match (← instantiateMVars d.type).consumeMData.getAppFnArgs with
    | (``Eq, #[_, a, b]) =>
      match a.getAppFnArgs with
      | (``Mem.ok, #[m, _, _, _]) => c ← ok c m h
      | (``Mem.room, #[m, p, _, _]) =>
        c ← ok c m (← mkAppM ``Ly.room_ok #[h])
        c := { c with opened := c.opened.push (m, (ptrParts p)[0]!, ← mkAppM ``Ly.room_opened #[h]) }
      | (``Mem.opened, #[m, x]) => if b.isConstOf ``Bool.true then c := { c with opened := c.opened.push (m, x, h) }
      | (``Ptr.apart, _) => c ← fact c (← mkAppM ``Iff.mp #[← app ``Ly.apart_iff #[] #[] >>= fun i => do
          discard (isDefEq (← inferType i).appFn!.appArg! (← inferType h)); instantiateMVars i, h])
      | (``Mem.read, #[m, p, n]) => c := { c with regions := c.regions.push ⟨m, p, n, b, h⟩ }
      | (``Mem.extent, #[m, x]) => c := { c with extents := c.extents.push (m, x, b, h) }
      | _ => pure ()
    | (``Mem.Holds, #[m, p, l]) =>
      c ← ok c m (← mkAppM ``Ly.holds_ok #[h])
      c := { c with regions := c.regions.push ⟨m, p, ← lenE l, mkApp (mkConst ``bytes) l, ← mkAppM ``Ly.holds_read #[h]⟩ }
    | (``Mem.Data, #[m, g, _, l]) =>
      let (n, e) ← (normLen (← lenE l)).run c
      c ← fact c (← mkAppM ``Ly.data_size #[h])
      let r ← mkAppM ``Ly.data_read #[h]
      c := { c with extents := c.extents.push (m, g, n, ← mkEqTrans (← mkAppM ``Ly.data_extent #[h]) e),
                    aligned := c.aligned.push (m, ← mkAppM ``Ly.data_aligned #[h]),
                    regions := c.regions.push ⟨m, (← inferType r).appFn!.appArg!.appFn!.appArg!, ← lenE l, l, r⟩ }
      closed := closed.push (m, ← mkAppM ``Ly.data_opened #[h])
    | (``Mem.Buf, #[m, v, l]) => c := { c with bufs := c.bufs.push (m, v, l, h) }
    | (``Val.clear, #[v, _, _, _]) =>
      if v.isAppOf ``Val.ptr then
        let k ← mkAppM ``Ly.clear_apart #[h]
        let i ← app ``Ly.apart_iff #[] #[]
        discard (isDefEq (← inferType i).appFn!.appArg! (← inferType k))
        c ← fact c (← mkAppM ``Iff.mp #[← instantiateMVars i, k])
      else c := { c with clears := c.clears.push h }
    | _ => pure ()
  for (m, k) in closed do
    for (m', _, h) in c.opened do if m == m' then c ← fact c (← mkAppM ``Mem.ne_of_opened #[h, k])
  pure c

end NistP.Edge.Tac
