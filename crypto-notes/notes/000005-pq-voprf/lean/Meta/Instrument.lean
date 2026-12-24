import Lean
import Sylvanite.Spec.Leak.Prim
/-!
Trusted. `instrument f ..` defines `Of.g.tr`, the trace of `g`, for each translated function `g` that `f`
reaches. Terms of other forms than those below are refused. Drops and dead code have no event, and a box has one
only as a node of a recursive type; tools/leak_counts.py checks that no branch and no `with_capacity` is dropped.
-/
open Lean Meta Elab Command Aeneas.Std

namespace Sylvanite.Leak.Instrument

def trace : Expr := mkConst ``Trace
def oneOp : Expr := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Ev) (mkConst ``Ev.op) (mkApp (mkConst ``List.nil [0]) (mkConst ``Ev))

/-- Puts the events of the operands in front of t. -/
def pre (ps : Array Expr) (t : Expr) : Expr := ps.foldr (mkApp2 (mkConst ``Tr.pre)) t

def translated (n : Name) : CoreM Bool := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return false
  return (`Sylvanite.Gen).isPrefixOf env.header.moduleNames[i]!

def trOf (f : Name) : Name := `Sylvanite.Leak.Of ++ f ++ `tr

def primOf (n : Name) : Name := `Sylvanite.Leak.Prim ++ n.replacePrefix `Aeneas.Std .anonymous

/-- Reduces a type, but not past the types of the library. -/
partial def headType (ty : Expr) : MetaM Expr := do
  let ty ← whnfCore (← instantiateMVars ty)
  let .const n _ := ty.getAppFn | return ty
  if (← getEnv).find? n matches some (.inductInfo _) || n == ``Result then return ty
  if let some ty' ← unfoldDefinition? ty then return ← headType ty'
  let ty' ← whnfD ty
  if ty' == ty then return ty else headType ty'

def isScalar (ty : Expr) : MetaM Bool := do
  return [``UScalar, ``IScalar, ``Bool].any (← headType ty).isAppOf

def returnsResult (ty : Expr) : MetaM Bool := forallTelescope ty fun _ b => return b.isAppOf ``Result

/-- Assumed to take a time that does not depend on the operands: one event `op` as a step, none inside a pure term. -/
def free (n : Name) : Bool :=
  let s := (n.replacePrefix `Aeneas.Std .anonymous).toString
  ["UScalar.cast", "UScalar.hcast", "IScalar.cast", "IScalar.hcast", "UScalar.cast_fromBool", "HNeg.hNeg", "OfNat.ofNat", "Neg.neg",
   "Not", "And", "Or", "Decidable.decide", "and", "or", "not", "Bool.and", "Bool.or", "Bool.not", "massert",
   "Slice.len", "alloc.vec.Vec.len", "alloc.vec.Vec.deref", "alloc.vec.Vec.deref_mut", "alloc.vec.Vec.new",
   "Array.to_slice", "Array.to_slice_mut", "Array.make", "Array.empty", "Unit.unit", "core.result.Result.is_ok", "core.mem.replace", "core.clone.impls.CloneBool.clone",
   "core.option.Option.is_some", "core.option.Option.is_none",
   "sylvanite_ct.hide_ref", "sylvanite_ct.keep",
   "sylvanite_ct.if_top_bit64",
   "sylvanite_ct.barrier8", "sylvanite_ct.barrier32", "sylvanite_ct.barrier64",
   "sylvanite_ct.wasm_barrier8", "sylvanite_ct.wasm_barrier32", "sylvanite_ct.wasm_barrier64"].contains s
  || ["U8", "U16", "U32", "U64", "U128", "Usize", "I8", "I16", "I32", "I64", "I128"].any fun t =>
    [s!"{t}.ofNat", s!"{t}.ofInt", s!"core.num.{t}.MAX", s!"core.num.{t}.wrapping_add", s!"core.num.{t}.wrapping_sub",
     s!"core.num.{t}.wrapping_mul", s!"core.clone.impls.Clone{t}.clone",
     s!"core.cmp.impls.PartialEq{t}.eq", s!"core.num.{t}.to_be_bytes", s!"core.num.{t}.to_le_bytes",
     s!"core.num.{t}.from_be_bytes", s!"core.num.{t}.from_le_bytes"].contains s

/-- The same, if the first argument is a scalar type (128 bits included). -/
def freeOnScalars : List Name :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor, ``Complement.complement,
   ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Eq, ``Ne, ``bne, ``BEq.beq]

/-- A bound on the bytes of a value, with fields rounded up to 16. It needs types without `repr` and
elements that are not references, which tools/leak_counts.py checks. -/
partial def size (ty : Expr) : MetaM Expr := do
  let ty ← headType ty
  let args := ty.getAppArgs
  let up (e : Expr) := mkNatMul (mkNatDiv (mkNatAdd e (mkNatLit 15)) (mkNatLit 16)) (mkNatLit 16)
  if ty.isAppOf ``UScalar || ty.isAppOf ``IScalar then
    let bits := (← whnfD args[0]!).constName!.getString!.drop 1
    return mkNatLit (bits.toNat?.getD 64 / 8)
  if ty.isAppOf ``Bool then return mkNatLit 1
  -- Assumed: a type parameter stands for at most 256 bytes. Only the trie of code/reduce needs this.
  if ty.isFVar then return mkNatLit 256
  if ty.isAppOf ``alloc.vec.Vec then return mkNatLit 24
  if ty.isAppOf ``Slice then return mkNatLit 16
  if ty.isAppOf ``Aeneas.Std.Array then
    return mkNatMul (← mkAppM ``UScalar.val #[args[1]!]) (← size args[0]!)
  let .const n ls := ty.getAppFn | throwError "size of {ty}"
  let some (.inductInfo i) := (← getEnv).find? n | throwError "size of {ty}"
  let mut r := mkNatLit (if i.ctors.length > 1 then 16 else 0)
  for c in i.ctors do
    r ← forallTelescope (← inferType (mkAppN (mkConst c ls) args)) fun xs _ =>
      xs.foldlM (init := r) fun r x => do
        let t ← inferType x
        -- A field of a recursive type that mentions the type is a box.
        if t.getUsedConstants.any i.all.contains then return mkNatAdd r (mkNatLit 16)
        return mkNatAdd r (up (← size t))
  return r
where mkNatDiv (a b : Expr) := mkApp2 (mkConst ``Nat.div) a b

/-- Types already found not to be traits. -/
initialize plain : IO.Ref NameSet ← IO.mkRef {}

/-- The fields of a trait instance that are methods or instances of other traits. -/
partial def methods (inst : Expr) : MetaM (Array Expr) := do
  let ty ← headType (← inferType inst)
  let .const n _ := ty.getAppFn | return #[]
  if (← plain.get).contains n then return #[]
  let ms ← go ty n
  if ms.isEmpty then plain.modify (·.insert n)
  return ms
where go (_ : Expr) (n : Name) : MetaM (Array Expr) := do
  unless isStructure (← getEnv) n && n != ``Prod && [`Aeneas, `Sylvanite].contains (← findModuleOf? n).get!.getRoot do return #[]
  (← (getStructureFields (← getEnv) n).mapM (mkProjection inst)).filterM fun f => do
    return (← returnsResult (← inferType f)) || !(← methods f).isEmpty

def tuple (mk : Name) (unit : Name) (xs : Array Expr) : MetaM Expr :=
  xs.foldrM (fun a b => mkAppM mk #[a, b]) (mkConst unit)

/-- The type of the traces of the methods of an instance. -/
partial def dictType (inst : Expr) : MetaM Expr := do
  tuple ``Prod ``Unit (← (← methods inst).mapM fun f => do
    let ty ← inferType f
    if ← returnsResult ty then forallTelescope ty fun xs _ => mkForallFVars xs trace else dictType f)

/-- The traces of the methods of the instances that are parameters. -/
abbrev M := ReaderT (Std.HashMap Expr Expr) MetaM

/-- Splits a call of a method into the instance, the method and the arguments. -/
def method? (e : Expr) : MetaM (Option (Expr × Expr × Array Expr)) := do
  let .const n _ := e.getAppFn | return none
  let some p ← getProjectionFnInfo? n | return none
  let args := e.getAppArgs
  unless p.numParams < args.size do return none
  if (← methods args[p.numParams]!).isEmpty then return none
  return some (args[p.numParams]!, mkAppN e.getAppFn args[:p.numParams + 1], args[p.numParams + 1:])

/-- Values of the type own no heap memory. -/
partial def heapFree (ty : Expr) : MetaM Bool := do
  let ty ← headType ty
  if ty.isAppOf ``Prod then return (← heapFree ty.appFn!.appArg!) && (← heapFree ty.appArg!)
  if ty.isAppOf ``Aeneas.Std.Array then heapFree ty.appFn!.appArg! else isScalar ty

/-- The body of a method of a known instance. -/
def resolve (inst f : Expr) (args : Array Expr) : MetaM Expr := do
  if inst.isAppOf ``BuiltinClone then
    unless ← heapFree inst.appArg! do throwError "refused: {inst}"
  let c ← whnfD inst
  let some p ← getProjectionFnInfo? f.getAppFn.constName! | throwError "method {f}"
  unless ← isConstructorApp c do throwError "unknown instance {inst}"
  let e := c.getAppArgs[p.numParams + p.i]!.beta args
  if e.isAppOf ``liftFun1 then return (← unfoldDefinition e).headBeta else return e

mutual
/-- The entry of a dictionary for a parameter, or for an instance inside one. -/
partial def known (inst : Expr) : M (Option Expr) := do
  if let some d := (← read)[inst]? then return d
  let some (parent, f, #[]) ← method? inst | return none
  let some d ← known parent | return none
  return ← entry d parent f

partial def entry (d inst f : Expr) : MetaM Expr := do
  let some i := (← methods inst).findIdx? (·.getAppFn == f.getAppFn) | throwError "method {f}"
  mkAppM ``Prod.fst #[← i.foldM (fun _ _ d => mkAppM ``Prod.snd #[d]) d]

partial def dict (inst : Expr) : M Expr := do
  if let some d ← known inst then return d
  tuple ``Prod.mk ``Unit.unit (← (← methods inst).mapM fun f => do
    let ty ← inferType f
    if ← returnsResult ty then forallTelescope ty fun xs _ => do mkLambdaFVars xs (← tr (mkAppN f xs)) else dict f)

/-- The events of evaluating the operands of an application. -/
partial def operands (e : Expr) : M (Array Expr) := do
  let info ← getFunInfoNArgs e.getAppFn e.getAppNumArgs
  let mut r := #[]
  for a in e.getAppArgs, p in info.paramInfo do
    let ty ← inferType a
    if p.isInstImplicit || (← isProof a) || (ty.isSort && !ty.isProp) || !(← methods a).isEmpty then continue
    r := r ++ (← pureTr a)
  return r

/-- The entry of Prim for a library function. -/
partial def prim? (e : Expr) : M (Option Expr) := do
  let .const n _ := e.getAppFn | return none
  unless (← getEnv).contains (primOf n) do return none
  unless (← findModuleOf? (primOf n)) == some `Sylvanite.Spec.Leak.Prim do throwError "{primOf n} is not in Prim"
  let mut r := mkConst (primOf n)
  let mut args := e.getAppArgs.toList
  let mut last := default
  repeat
    let .forallE x ty _ _ ← whnfCore (← inferType r) | break
    if x == `sz then r := mkApp r (← size e.getAppArgs[0]!)
    else if x == `cl then
      r := mkApp r (← withLocalDeclD `a ty.bindingDomain! fun a => do
        mkLambdaFVars #[a] (← tr (mkApp (← mkProjection last `clone) a)))
    else if ty.isAppOf ``Filler then
      let own ← translated ((← headType ty.appArg!).getAppFn.constName?.getD default)
      r := mkApp r (← if own then pure (mkApp (mkConst ``Filler.own) ty.appArg!) else synthInstance ty)
    else if [``Obs, ``Word].any ty.isAppOf then r := mkApp r (← synthInstance ty)
    else
      let a :: rest := args | throwError "partial application {e}"
      -- An index must be one of the library's.
      if ty.isAppOf ``core.slice.index.SliceIndex || ty.isAppOf ``core.ops.index.Index || ty.isAppOf ``core.ops.index.IndexMut then
        let b := if a.isAppOf ``core.ops.index.IndexSlice || a.isAppOf ``core.ops.index.IndexMutSlice then a.appArg! else a
        unless b.getAppFn.isConst && (`Aeneas.Std.core.slice.index).isPrefixOf b.getAppFn.constName! do
          throwError "index {a}"
      if ty.isAppOf ``core.convert.From && !a.isAppOf ``core.convert.FromSame then throwError "conversion {a}"
      r := mkApp r a; last := a; args := rest
  unless args.isEmpty do throwError "arity of {e}"
  return r

partial def isFree (e : Expr) : M Bool := do
  let .const n _ := e.getAppFn | return false
  if freeOnScalars.contains n then isScalar e.getAppArgs[0]! else return free n

/-- The events of a term without effects. -/
partial def pureTr (e : Expr) : M (Array Expr) := do
  match e with
  | .fvar _ | .lit _ => return #[]
  | .mdata _ b | .proj _ _ b => pureTr b
  | .letE _ _ v b _ => if (← pureTr v).isEmpty then pureTr (b.instantiate1 v) else throwError "refused: {e}"
  | .const .. | .app .. =>
    let ps ← operands e
    if let some p ← prim? e then return ps.push p
    -- A variable that is applied ends a borrow.
    let .const n _ := e.getAppFn | if e.getAppFn.isFVar then return ps else throwError "refused: {e}"
    if let some (.ctorInfo c) := (← getEnv).find? n then
      -- Aeneas does not show boxes; a node of a translated recursive type stands for one.
      unless (← getConstInfoInduct c.induct).isRec && (← translated n) do return ps
      return ps.push (← mkListLit (mkConst ``Ev) [mkApp (mkConst ``Ev.alloc) (← size (← inferType e))])
    if (← isFree e) || (← getProjectionFnInfo? n).any (!·.fromClass) then return ps
    if ← translated n then
      if e.isConst && !(← returnsResult (← inferType e)) || n.getString! == "read_discriminant" then return ps
    throwError "refused: {e}"
  | _ => throwError "refused: {e}"

/-- The trace of a continuation, as a function of its argument. -/
partial def trFun (k : Expr) : M Expr := do
  if k.isAppOfArity ``uncurry 4 then
    let #[α, β, γ, f] := k.getAppArgs | unreachable!
    return mkAppN k.getAppFn #[α, β, ← forallTelescope γ fun xs _ => mkForallFVars xs trace, ← trFun f]
  let .lam .. := k | throwError "refused: {k}"
  lambdaBoundedTelescope k 1 fun xs b => do
    mkLambdaFVars xs (← if (← inferType b).isForall then trFun b else tr b)

/-- The trace of a term of type Result. -/
partial def tr (e : Expr) : M Expr := do
  let e := e.consumeMData
  if let .letE x ty v b _ := e then
    return ← withLetDecl x ty v fun x => do
      mkLetFVars #[x] (pre (← pureTr v) (← tr (b.instantiate1 x))) (usedLetOnly := false)
  let args := e.getAppArgs
  let arm (i : Nat) (t : Expr) := mkApp2 (mkConst ``Tr.arm) (mkNatLit i) t
  if e.isAppOfArity ``Bind.bind 6 then
    return mkAppN (mkConst ``Tr.seq) #[args[2]!, ← tr args[4]!, args[4]!, ← trFun args[5]!]
  if e.isAppOfArity ``Result.ok 2 || e.isAppOfArity ``lift 2 then return pre (← pureTr args[1]!) oneOp
  if e.isAppOfArity ``Result.fail 2 then return oneOp
  if e.isAppOfArity ``ite 5 then
    return pre (← pureTr args[1]!) <| mkAppN (mkConst ``ite [1])
      #[trace, args[1]!, args[2]!, arm 0 (← tr args[3]!), arm 1 (← tr args[4]!)]
  if e.isAppOf ``uncurry && args.size ≥ 5 then
    return pre (← args[4:].toArray.flatMapM pureTr) (mkAppN (← trFun (mkAppN e.getAppFn args[:4])) args[4:])
  if e.isAppOfArity ``loop 4 then
    return pre (← pureTr args[3]!) <| mkAppN (mkConst ``Tr.loop) #[args[0]!, args[1]!, args[2]!, ← trFun args[2]!, args[3]!]
  if let some m ← matchMatcherApp? e then
    unless m.remaining.isEmpty do throwError "refused: {e}"
    let motive ← lambdaTelescope m.motive fun xs _ => mkLambdaFVars xs trace
    let alts ← (m.alts.zip m.altNumParams).mapIdxM fun i (a, n) => lambdaBoundedTelescope a n fun xs b => do
      let t ← tr b
      mkLambdaFVars xs (if m.alts.size > 1 then arm i t else t)
    let some u := m.uElimPos? | throwError "refused: {e}"
    return pre (← m.discrs.flatMapM pureTr)
      { m with motive, alts, matcherLevels := m.matcherLevels.set! u 1 }.toExpr
  let ps ← operands e
  if let some p ← prim? e then return pre ps p
  if ← isFree e then return pre ps oneOp
  if let some (inst, f, xs) ← method? e then
    if let some d ← known inst then
      return pre ps (mkAppN (← entry d inst f) xs)
    return ← tr (← resolve inst f xs)
  let .const f _ := e.getAppFn | throwError "refused: {e}"
  unless ← translated f do throwError "refused: {e}"
  define f
  let mut t := mkConst (trOf f)
  for a in args do
    t := mkApp t a
    unless (← methods a).isEmpty do t := mkApp t (← dict a)
  -- Aeneas makes functions of loops and their bodies; Rust does not call them.
  let inline := (f.toString.splitOn "_loop").length > 1
  return pre ps (if inline then t else mkApp (mkConst ``Tr.call) t)

partial def valueOf (f : Name) : MetaM Expr := do
  let .defnInfo d ← getConstInfo f | throwError "refused: {f}"
  unless d.levelParams.isEmpty && d.all == [f] do throwError "refused: {f}"
  let rec go (xs : List Expr) (ys : Array Expr) (body : Expr) : M Expr := do
    -- For an instance of a trait, the traces of its methods.
    let x :: xs := xs | mkLambdaFVars ys (← if ← returnsResult d.type then tr body else dict body)
    if (← methods x).isEmpty then return ← go xs (ys.push x) body
    withLocalDeclD `dict (← dictType x) fun d =>
      withReader (·.insert x d) (go xs (ys ++ #[x, d]) body)
  let value ← withLCtx {} {} <| forallTelescope d.type fun xs _ =>
    try go xs.toList #[] (d.value.beta xs) {} catch ex => throwError "in {f}: {ex.toMessageData}"
  instantiateMVars value

partial def define (f : Name) : MetaM Unit := do
  if (← getEnv).contains (trOf f) then return
  let value ← valueOf f
  addDecl <| .defnDecl <| mkDefinitionValEx (trOf f) [] (← inferType value) value
    (.regular (getMaxHeight (← getEnv) value + 1)) .safe [trOf f]
end

elab "instrument " fs:ident* : command => liftTermElabM do
  for f in fs do define (← realizeGlobalConstNoOverloadWithInfo f)

/-- All imported translated functions that return a `Result`, apart from those that format values as text. -/
elab "instrument_all" : command => liftTermElabM do
  let env ← getEnv
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Sylvanite.Gen).isPrefixOf m do continue
    for c in d.constants do
      if c matches .defnInfo _ && !c.name.isInternalDetail && c.levelParams.isEmpty && !(← isProjectionFn c.name)
          && !c.name.components.any [`CoreFmtDebug, `CoreFmtDisplay].contains && (← returnsResult c.type) then
        try define c.name catch ex => logError ex.toMessageData

end Sylvanite.Leak.Instrument
