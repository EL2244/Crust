import NistP.Kernel.Written
/-!
# Long evaluations, shared among modules

`plan x : T` runs the evaluation of `T` by compiled code, writes out the values between its long parts, names the parts `x.left0`, `x.left1`, ..
and proves `x.of : x.left0 → x.left1 → .. → T`.  With `:= e` the proof is `e`, whose tactics leave the parts.  `share x i n` proves share `i` of `n` of the parts, and `planned% x` is the proof of `T`.
-/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Elab

register_option kernel.whole : Nat := { defValue := 3000000, descr := "the effort up to which a plan leaves a part whole" }

def left (x : Name) (k : Nat) : Name := x ++ .mkSimple s!"left{k}"

syntax "plan " ident " : " term (" := " term)? : command
elab_rules : command | `(plan $x : $t $[:= $how]?) => Command.liftTermElabM <| roomy do
  noAsync
  let x := (← getCurrNamespace) ++ x.getId
  let (t, _) ← closed t (some (mkSort 0))
  let parts ← IO.mkRef (#[] : Array (Expr × Nat))
  closedParts.set true
  unless ← draft do planning.set <| some (kernel.whole.get (← getOptions), fun type cost => do
    let name := left x (← parts.get).size
    addDecl <| .defnDecl { name, levelParams := [], type := mkSort 0, value := type, hints := .abbrev, safety := .safe }
    let h ← withLCtx {} {} (mkFreshExprSyntheticOpaqueMVar (mkConst name))
    parts.modify (·.push (h, cost))
    return h)
  let g ← mkFreshExprMVar t
  unfolded.set {}
  try
    match how with
    | none => M.run (unsafe kernelDecide g.mvarId!)
    | some e => g.mvarId!.assign (← Term.elabTermEnsuringType e t); Term.synthesizeSyntheticMVarsNoPostponing
  finally planning.set none; closedParts.set false
  M.run do (← read).modify fun s => { s with solved := {}, proved := {} }      -- they hold under the premises only
  let (hs, costs) := (← parts.get).unzip
  addDecl <| .thmDecl { name := x ++ `of, levelParams := [], type := ← mkForallFVars hs t, value := ← mkLambdaFVars hs (← instantiateMVars g) }
  discard <| addPlain (x ++ `costs) (toTypeExpr (List Nat)) (toExpr costs.toList)
  logInfo m!"{x}: {costs.size} parts, effort {costs.foldl (· + ·) 0 / 1000000} million, the longest {costs.foldl max 0 / 1000000}"

def costs (x : Name) : MetaM (Array Nat) := do
  let some (_, l) := (← getConstInfoDefn (x ++ `costs)).value.listLit? | throwError "{x} is no plan"
  return l.toArray.map (·.nat?.getD 0)

/-- The longest parts first, each to the share with the least work. -/
def shares (costs : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut (load, to) := (Array.replicate n 0, Array.replicate costs.size 0)
  for (c, k) in costs.zipIdx.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2 < b.2 do
    let i := (load.zipIdx.foldl (fun a b => if b.1 < a.1 then b else a) (load[0]!, 0)).2
    (load, to) := (load.modify i (· + c + 1), to.set! k i)
  return to

elab "share " x:ident i:num n:num : command => Command.liftTermElabM <| roomy do
  noAsync
  let x := (← getCurrNamespace) ++ x.getId
  for (s, k) in (shares (← costs x) n.getNat).zipIdx do
    unless s == i.getNat do continue
    let t := (← getConstInfoDefn (left x k)).value
    let g ← mkFreshExprMVar t
    unfolded.set {}
    withOptions (kernel.piece.set · 40) <| M.run do
      if let some (_, l, r) := t.eq? then if l.isAppOf ``iter then unsafe alignConsts r
      let known ← handlers.get
      let own := t.eq?.bind fun (_, l, _) => if l.isAppOf ``iter then (l.getArg! 1).getAppFn.constName?.map (·, l) else none
      unless ← (own.bind fun (f, l) => (·, l) <$> known.find? f).elim (pure false) (fun (h, l) => h (unsafe kernelDecide) g.mvarId! l) do unsafe kernelDecide g.mvarId!
    addDecl <| .thmDecl { name := left x k ++ `holds, levelParams := [], type := mkConst (left x k), value := ← instantiateMVars g }

elab "planned% " x:ident : term => do
  let x := (← getCurrNamespace) ++ x.getId
  return mkAppN (mkConst (x ++ `of)) ((Array.range (← costs x).size).map fun k => mkConst (left x k ++ `holds))

end NistP.Kernel
