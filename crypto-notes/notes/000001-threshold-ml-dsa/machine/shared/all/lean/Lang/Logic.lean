import Lang.LogicStep
/-! The tactics vc_for, vc_forE, vc_cut, vc_cutE, vc_state. -/
namespace Threshold.Vc
open Lean Meta Elab Tactic
open Threshold.Lang hiding Expr check trace value loop

/-- The variables and arrays that a statement writes. -/
partial def writes (c : Expr) (acc : Array Nat × Array Nat) : MetaM (Array Nat × Array Nat) := do
  let (k, a) ← ctor c
  let add (l : Array Nat) (x : Nat) := if l.contains x then l else l.push x
  let base (s : Expr) : MetaM Nat := do natOf (← ctor s).2[0]!
  match k with
  | ``Stmt.seq => writes a[1]! (← writes a[0]! acc)
  | ``Stmt.ite => writes a[2]! (← writes a[1]! acc)
  | ``Stmt.set | ``Stmt.reveal => return (add acc.1 (← natOf a[0]!), acc.2)
  | ``Stmt.put => return (acc.1, add acc.2 (← natOf a[0]!))
  | ``Stmt.for => writes a[3]! (add acc.1 (← natOf a[0]!), acc.2)
  | ``Stmt.xof => return (acc.1, add acc.2 (← base a[1]!))
  | ``Stmt.reveals | ``Stmt.commit => return (acc.1, add acc.2 (← base a[0]!))
  | ``Stmt.call =>
    let (xk, xa) ← ctor a[3]!
    let mut r := acc
    if xk == ``Option.some then r := (add acc.1 (← natOf xa[1]!), acc.2)
    for p in ← listOf (← ctor a[0]!).2[3]!, s in ← listOf a[5]! do
      if (← whnfD (← ctor p).2[4]!).isConstOf ``Bool.true then r := (r.1, add r.2 (← base s))
    return r
  | _ => return acc

/-- The assertion t as a function of the index (if any), the written variables and arrays, and the events (if ev). In t the names of
the program stand for the values at that point, and x₀ for the value of x before the statement. -/
def assertion (w : Wp) (t : Term) (i? : Option Nat) (xs ys : Array Nat) (ev : Bool) : TermElabM Expr := do
  let (vn, an) ← names
  let old (n : Name) := n.appendAfter "₀"
  let lets := ((List.range w.cx.vs.size).toArray.filter (some · != i?)).map (fun j => (if xs.contains j then old vn[j]! else vn[j]!, nat, w.cx.vs[j]!)) ++
    (List.range w.cx.as.size).toArray.map (fun j => (if ys.contains j then old an[j]! else an[j]!, vec, w.cx.as[j]!)) ++
    (if ev then #[(old `tr, events, w.tr)] else #[])
  let rec go (l : List (Name × Expr × Expr)) (fv : Array Expr) : TermElabM Expr := do
    match l with
    | (n, ty, v) :: r => withLetDecl n ty v fun x => go r (fv.push x)
    | [] =>
      let ds := (i?.toArray ++ xs).map (fun j => (vn[j]!, nat)) ++ ys.map (fun j => (an[j]!, vec)) ++ (if ev then #[(`tr, events)] else #[])
      withLocalDeclsD (ds.map fun (n, ty) => (n, fun _ => pure ty)) fun bs => do
        let P ← Term.withSynthesize (Term.elabTermEnsuringType t (mkSort 0))
        mkLambdaFVars bs ((← instantiateMVars P).replaceFVars fv (lets.map (·.2.2)))
  go lets.toList #[]

/-- The assertion as a predicate on lists. -/
def onLists (P : Expr) (idx : Bool) (xs ys : Array Nat) (ev : Bool) : MetaM Expr :=
  withLocalDeclD `k nat fun k => withLocalDeclD `vs lnat fun vs => withLocalDeclD `as lvec fun as => withLocalDeclD `tr events fun tr =>
    mkLambdaFVars ((if idx then #[k] else #[]) ++ #[vs, as] ++ (if ev then #[tr] else #[]))
      (P.beta ((if idx then #[k] else #[]) ++ xs.map (fun j => mkApp4 (mkConst ``List.getD [0]) nat vs (num j) (num 0)) ++
        ys.map (fun j => mkApp4 (mkConst ``List.getD [0]) vec as (num j) emptyVec) ++ (if ev then #[tr] else #[])))

/-- A proof of: for all first, and all values of xs' (the index first, if any) and ys with P, target. The proof rests on a new goal. -/
def havoc (g : MVarId) (w : Wp) (P : Expr) (first : Array Expr) (firstNames : Array Name) (k? : Option Expr) (i? : Option Nat) (keep : Bool)
    (xs ys : Array Nat) (ev : Bool) (hyp : Name) (target : Array Expr → Expr → Expr → Expr) : TermElabM (Expr × MVarId) := do
  let (vn, an) ← names
  let xs' := i?.toArray ++ xs
  let upTo (fv : Array Expr) (n : Nat) := (List.range n).foldl (fun l j => l.setIfInBounds ys[j]! fv[xs'.size + 2 * j]!) w.cx.as
  let ds : Array (Name × (Array Expr → TermElabM Expr)) := xs'.map (fun _ => (`x, fun _ => pure nat)) ++
    (List.range ys.size).toArray.flatMap (fun n => #[(`b, fun _ => pure vec), (`h, fun fv =>
      pure (mkNatEq (mkSize fv.back!) (mkSize (mkGetD vec (mkList vec (upTo fv n)) ys[n]! emptyVec))))]) ++
    (if ev then #[(`tr, fun _ => pure events)] else #[])
  let szs ← ys.mapM fun j => sizeOf w.cx.fs w.cx.as[j]!
  let (pf, m) ← withLocalDeclsD ds fun fv => do
    let xv := fv[:xs'.size].toArray
    let bv := (List.range ys.size).toArray.map fun j => fv[xs'.size + 2 * j]!
    let tr := if ev then fv.back! else w.tr
    let vs := (xs'.zip xv).foldl (fun l (j, v) => l.setIfInBounds j v) w.cx.vs
    let as := (ys.zip bv).foldl (fun l (j, v) => l.setIfInBounds j v) w.cx.as
    withLocalDeclD `inv (P.beta (k?.toArray ++ xv[i?.toArray.size:].toArray ++ bv ++ (if ev then #[tr] else #[]))) fun inv =>
    withLocalDeclsD ((bv.zip szs).map fun (b, n, _) => (`h, fun _ => pure (mkNatEq (mkSize b) n))) fun hs => do
      let xk := if keep then xv else xv[i?.toArray.size:].toArray
      let tl := (if ev then #[tr] else #[]) ++ #[inv]
      let T ← mkForallFVars (first ++ xk ++ (bv.zip hs).flatMap (fun (b, h) => #[b, h]) ++ tl) (target vs (mkList vec as) tr)
      let m ← withLCtx (← g.getDecl).lctx (← g.getDecl).localInstances (newGoal g T)
      let args ← (List.range ys.size).toArray.flatMapM fun j => return #[bv[j]!, ← thm ``sz_nth [(`A, w.cx.as[ys[j]!]!), (`B, bv[j]!), (`j, num ys[j]!),
        (`n, szs[j]!.1), (`l, mkList vec (upTo fv j)), (`hb, fv[xs'.size + 2 * j + 1]!), (`h, ← nth vec emptyVec (upTo fv j) ys[j]!), (`hn, szs[j]!.2)]]
      return (← mkLambdaFVars (first ++ fv ++ #[inv]) (mkAppN m (first ++ xk ++ args ++ tl)), m.mvarId!)
  let body := P.getLambdaBody
  let n := P.getNumHeadLambdas
  let off := k?.toArray.size
  let xn ← (List.range xs.size).toArray.mapM fun j => if body.hasLooseBVar (n - 1 - (off + j)) then pure vn[xs[j]!]! else mkFreshUserName vn[xs[j]!]!
  let junk ← if keep then i?.toArray.mapM fun j => mkFreshUserName vn[j]! else pure #[]
  return (pf, ← introsAs m (firstNames ++ junk ++ xn ++ ys.flatMap (fun j => #[an[j]!, pre "sz_" an[j]!]) ++ (if ev then #[`tr] else #[]) ++ #[hyp]))

def andTr (tr rest : Expr) : Expr := lamPost (mkAnd (mkApp3 (mkConst ``Eq [1]) events (.bvar 0) tr) rest)
def nums (l : Array Nat) : Expr := mkList nat (l.map num)

def forLoop (t : Term) (ev : Bool) : TacticM Unit := onMain fun g side => do
  let (g, w) ← single g side
  let (k, a) ← ctor w.c
  unless k == ``Stmt.for do throwError "the next statement is no loop"
  let i ← natOf a[0]!
  let (xs, ys) ← writes a[3]! (#[], #[])
  let xs := xs.filter (· != i)
  let (l, hl) ← evalE w.cx a[1]!
  let (h, hh) ← evalE w.cx a[2]!
  let hle ← w.cx.need (mkNatLE l h)
  let P ← assertion w t (some i) xs ys ev
  let I ← onLists P true xs ys ev
  let h0T := I.beta (#[l, w.cx.vsE, w.cx.asE] ++ (if ev then #[w.tr] else #[]))
  let h0 ← mkFreshExprSyntheticOpaqueMVar h0T `init
  let m0 ← normGoal h0.mvarId! h0T
  let kn := (← names).1[i]!
  let (hs, ms) ← withLocalDeclD `k nat fun k => withLocalDeclD `h1 (mkNatLE l k) fun h1 => withLocalDeclD `h2 (mkNatLT k h) fun h2 =>
    havoc g w P #[k, h1, h2] #[kn, pre "lo_" kn, pre "hi_" kn] (some k) (some i) false xs ys ev `inv fun vs as tr =>
      let k1 := mkNatAdd k (num 1)
      mkWp w.O a[3]! (mkList nat (vs.setIfInBounds i k)) as tr
        (if ev then (mkApp I k1).headBeta else andTr tr (mkApp3 I k1 (.bvar 2) (.bvar 1)).headBeta) w.H
  let (he, me) ← havoc g w P #[] #[] (some h) (some i) true xs ys ev `inv fun vs as tr => w.post (mkList nat vs) as tr
  g.assign (← thm (if ev then ``wp_forE else ``wp_for) ([(`i, a[0]!), (`l, l), (`h, h), (`lo, a[1]!), (`hi, a[2]!), (`body, a[3]!), (`xs, nums xs),
    (`ys, nums ys), (`I, I), (`hl, hl), (`hh, hh), (`hle, hle), (`hw, rflTrue), (`h0, h0), (`hs, hs), (`he, he)] ++ w.base))
  ms.setTag `step
  return [m0, ms, me]

def cut (t : Term) (ev : Bool) : TacticM Unit := onMain fun g side => do
  let (g, w) ← single g side
  let (xs, ys) ← writes w.c (#[], #[])
  let P ← assertion w t none xs ys ev
  let I ← onLists P false xs ys ev
  let h ← mkFreshExprSyntheticOpaqueMVar (mkWp w.O w.c w.cx.vsE w.cx.asE w.tr
    (if ev then I else andTr w.tr (mkApp2 I (.bvar 2) (.bvar 1)).headBeta) w.H) `cut
  let (k, m) ← havoc g w P #[] #[] none none false xs ys ev `hcut fun vs as tr => w.post (mkList nat vs) as tr
  g.assign (← thm (if ev then ``wp_cutE else ``wp_cut) ([(`c, w.c), (`xs, nums xs), (`ys, nums ys), (`I, I), (`hw, rflTrue), (`h, h), (`k, k)] ++ w.base))
  return [h.mvarId!, m]

/-- The invariant before round k, in the names of the program. Goals: init, step, and the rest of the program. -/
elab "vc_for " t:term : tactic => forLoop t false
/-- For loops with events; the invariant may speak of tr and tr₀. -/
elab "vc_forE " t:term : tactic => forLoop t true
/-- What holds after the next statement (an if, as a rule). Goals: cut, and the rest of the program. -/
elab "vc_cut " t:term : tactic => cut t false
elab "vc_cutE " t:term : tactic => cut t true
/-- Shows the values of all variables and arrays, and the next statement. -/
elab "vc_state" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let w ← getWp t (← Refs.new)
  let (vn, an) ← names
  let mut m := m!"next: {(← ctor w.c).1}"
  for n in vn ++ an, v in w.cx.vs ++ w.cx.as do m := m ++ m!"\n{n} = {v}"
  logInfo m

open PrettyPrinter in
@[app_unexpander wp] def showWp : Unexpander
  | `($_ $_ $_ $vs $as $tr $_ $_) => `($(mkIdent `wp_at) $vs $as $tr)
  | _ => throw ()

end Threshold.Vc
