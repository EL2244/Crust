import Meta.Check
import Sylvanite.Spec.Lemmas.Traced.SeqLogic
/-!
Untrusted. `seq_theorems f ..` (or `seq_all`) proves `Sylvanite.Leak.Seq.of.f`: for all arguments, the call of `f` under
`Hasher.oracle` with its trace satisfies `Code.Seq`; `Seq.runs.f` is the form with whole traces.
-/
open Lean Meta Elab Command Aeneas.Std sylvanite_core

namespace Sylvanite.Leak.Seq
open Instrument Check

structure Ctx where (O O' : Expr)
abbrev S := ReaderT Ctx MetaM

initialize done : IO.Ref (Std.HashMap (Name × Name × Array Expr) Name) ← IO.mkRef {}

def bytes : Expr := mkConst ``Final.Bytes
def oracle (O : Expr) : Expr := mkApp (mkConst ``Hasher.oracle) O

/-- The state types do not depend on the oracle. -/
def plain (e : Expr) : Expr := e.replace fun x =>
  if x.isAppOfArity ``Hasher.toHashState 1 && x.appArg!.isAppOf ``Hasher.oracle then
    some (mkApp2 (mkConst ``HashState.mk) bytes bytes) else none

def other (e : Expr) : S Expr := return e.replaceFVar (← read).O (← read).O'
def rule (n : Name) (xs : Array Expr) : S Expr := return mkAppN (mkConst n) (#[(← read).O, (← read).O'] ++ xs)
def four (e t : Expr) : S (Array Expr) := return #[e, t, ← other e, ← other t]
def mkK (α e t : Expr) : S Expr := do rule ``K (#[α] ++ (← four e t))

mutual
partial def walk (α e t : Expr) : S Expr := do
  let e := head e; let t := head t
  let O := (← read).O.fvarId!
  if !e.containsFVar O && !t.containsFVar O then return ← rule ``K.refl #[α, e, t]
  let a := e.getAppArgs; let ta := t.getAppArgs
  let same (x : Expr) : S Unit := if x.containsFVar O then throwError "seq: {x} depends on the oracle" else pure ()
  if t.isAppOf ``Tr.pre then
    same ta[0]!
    return ← rule ``K.pre (#[α, ta[0]!] ++ (← four e ta[1]!) ++ #[← walk α e ta[1]!])
  if t.isAppOf ``Tr.arm then
    return ← rule ``K.arm (#[α, ta[0]!] ++ (← four e ta[1]!) ++ #[← walk α e ta[1]!])
  if t.isAppOf ``Tr.call then
    return ← rule ``K.call (#[α] ++ (← four e ta[0]!) ++ #[← walk α e ta[0]!])
  if e.isLet then
    return ← walk α (e.letBody!.instantiate1 e.letValue!) (t.letBody!.instantiate1 t.letValue!)
  if e.isAppOfArity ``Bind.bind 6 then
    let β := a[2]!
    let h ← withLocalDeclD `a β fun x => do mkLambdaFVars #[x] (← walk α (mkApp a[5]! x) (mkApp ta[3]! x))
    return ← rule ``K.bind (#[β, α] ++ (← four a[4]! ta[1]!) ++
      #[a[5]!, ← other a[5]!, ta[3]!, ← other ta[3]!, ← walk β a[4]! ta[1]!, h])
  if e.isAppOfArity ``ite 5 then
    same a[1]!
    return ← rule ``K.ite #[α, a[1]!, a[2]!, a[3]!, a[4]!, ← other a[3]!, ← other a[4]!,
      ta[3]!, ta[4]!, ← other ta[3]!, ← other ta[4]!, ← walk α a[3]! ta[3]!, ← walk α a[4]! ta[4]!]
  if e.isAppOfArity ``loop 4 then
    same a[3]!
    let cf := mkApp2 (mkConst ``ControlFlow [0, 0]) a[0]! a[1]!
    let h ← withLocalDeclD `a a[0]! fun x => do mkLambdaFVars #[x] (← walk cf (mkApp a[2]! x) (mkApp ta[3]! x))
    return ← rule ``K.loop #[a[0]!, a[1]!, a[2]!, ← other a[2]!, ta[3]!, ← other ta[3]!, a[3]!, h]
  if let some m ← matchMatcherApp? e then
    let #[d] := m.discrs | throwError "seq: match on several values"
    same d
    let at' (x : Expr) : S Expr := do walk α (← reduce e x) (← reduce t x)
    if m.alts.size == 1 then return ← at' (← eta d)
    if ← isConstructorApp d then return ← at' d
    let ty := plain (← inferType d)
    let c ← read
    let motive ← withLocalDeclD `z ty fun z => do
      mkLambdaFVars #[z] (← mkK α (← setDiscr e z) (← setDiscr t z))
    return ← cases ty 0 motive d fun _ _ x => at' x c
  if let some (i, f, xs) ← method? e then
    if i.isAppOf ``Hasher.oracle then
      return ← rule (`Sylvanite.Leak.Seq.H ++ Name.mkSimple f.getAppFn.constName!.getString!) xs
    return ← walk α (← resolve i f xs) t
  let .const f _ := e.getAppFn | throwError "seq: {e}"
  unless t.isAppOf (trOf f) do throwError "seq: call {e} with trace {t}"
  let (nm, xs) ← context f ta
  rule nm xs

/-- The theorem for f at the instances and types among the arguments ts of its trace. -/
partial def context (f : Name) (ts : Array Expr) : S (Name × Array Expr) := do
  let info ← getFunInfo (mkConst (trOf f))
  -- 0: data, 1: fixed, 2: dictionary
  let mut kind := #[]
  for x in ts, p in info.paramInfo do
    let k ← if kind.size > 0 && kind.back! == 1 && !(← methods ts[kind.size - 1]!).isEmpty then pure 2
      else if p.hasFwdDeps || (← inferType x).isSort || !(← methods x).isEmpty then pure 1 else pure 0
    kind := kind.push k
  let pick (p : Nat → Bool) (xs : Array Expr) := (xs.zip kind).filterMap fun (x, k) => if p k then some x else none
  let c ← read
  let key := (← getMainModule, f, (pick (· != 0) ts).map (·.abstract #[c.O]))
  if key.2.2.any (·.hasFVar) then throwError "seq: fixed arguments of {f}"
  if let some nm := (← done.get)[key]? then return (nm, pick (· == 0) ts)
  let ci ← getConstInfo f; let ti ← getConstInfo (trOf f)
  let rec go (ty : Expr) (i : Nat) (xs vs : Array Expr) : S (Expr × Expr) := do
    if i == kind.size then
      let e := mkAppN (mkConst f) (pick (· != 2) xs)
      let α := plain (← inferType e).appArg!
      let h ← walk α (plain (ci.value!.beta e.getAppArgs)) (plain (ti.value!.beta xs))
      let vs := #[c.O, c.O'] ++ vs
      return (← mkForallFVars vs (← mkK α e (mkAppN (mkConst (trOf f)) xs)), ← mkLambdaFVars vs h)
    if kind[i]! != 0 then return ← go (ty.bindingBody!.instantiate1 ts[i]!) (i + 1) (xs.push ts[i]!) vs
    withLocalDeclD ty.bindingName! (plain ty.bindingDomain!) fun x =>
      go (ty.bindingBody!.instantiate1 x) (i + 1) (xs.push x) (vs.push x)
  let (ty, v) ← try go ti.type 0 #[] #[] catch ex => throwError "in {f}:\n{ex.toMessageData}"
  let nm := (← getMainModule) ++ `seq ++ Name.mkSimple s!"n{(← done.get).size}"
  addDecl <| .thmDecl { toConstantVal := ⟨nm, [], ty⟩, value := ← instantiateMVars v }
  done.modify (·.insert key nm)
  return (nm, pick (· == 0) ts)
end

def prove (f : Name) : MetaM Unit := do
    let fn ← mkArrow bytes (mkConst ``Block)
    withLocalDeclD `O fn fun O => withLocalDeclD `O' fn fun O' => do
      let e := mkApp (mkConst f) (oracle O)
      let t := mkApp2 (mkConst (trOf f)) (oracle O) (mkConst ``Cost.oracleTr)
      forallTelescope (plain (← instantiateForall (← inferType (mkConst f)) #[oracle O])) fun xs r => do
        let α := r.appArg!
        let h ← walk α (mkAppN e xs) (mkAppN t xs) ⟨O, O'⟩
        let m ← mkLambdaFVars #[O] (mkAppN e xs); let u ← mkLambdaFVars #[O] (mkAppN t xs)
        let ty := mkApp2 (mkConst ``Cost.Code.Seq) α (mkApp3 (mkConst ``Cost.code) α m u)
        let runs := `Sylvanite.Leak.Seq.runs ++ f
        let k ← mkK α (mkAppN e xs) (mkAppN t xs) ⟨O, O'⟩
        addDecl <| .thmDecl { toConstantVal := ⟨runs, [], ← mkForallFVars (xs ++ #[O, O']) k⟩
                              value := ← mkLambdaFVars (xs ++ #[O, O']) h }
        let v := mkApp4 (mkConst ``K.seq) α m u (mkAppN (mkConst runs) xs)
        addDecl <| .thmDecl
          { toConstantVal := ⟨`Sylvanite.Leak.Seq.of ++ f, [], ← mkForallFVars xs ty⟩, value := ← mkLambdaFVars xs v }

elab "seq_theorems " fs:ident* : command => liftTermElabM do
  for f in fs do prove (← realizeGlobalConstNoOverloadWithInfo f)

/-- Every traced function that hashes, is not generic and is not a loop. -/
elab "seq_all" : command => liftTermElabM do
  let env ← getEnv
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Sylvanite.Gen).isPrefixOf m do continue
    for c in d.constants do
      unless env.contains (trOf c.name) && c.type.isForall && c.type.bindingDomain!.isConstOf ``Hasher &&
        !env.contains (`Sylvanite.Leak.Seq.of ++ c.name) && (c.name.toString.splitOn "_loop").length == 1 do continue
      let mono ← forallTelescope c.type fun xs r => do
        pure (r.isAppOf ``Result) <&&> xs[1:].toArray.allM fun x => do
          let ty ← inferType x
          return !ty.isSort && (← methods x).isEmpty &&
            !(← xs.anyM fun y => return (← inferType y).containsFVar x.fvarId!)
      if mono then prove c.name

end Sylvanite.Leak.Seq
