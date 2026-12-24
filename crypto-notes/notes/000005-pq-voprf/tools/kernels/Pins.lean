/-
pins env MODULE... -- THEOREM...   reads the compiled modules
pins export FILE -- THEOREM...     reads an export, the text that the independent kernels check
Prints, for tools/claims.py, one line per constant that the statements of the theorems unfold to:
kind, name, module, canonical text, names used. The text leaves out what cannot change the meaning of a statement:
proofs, and names of bound variables and of universes. The helpers that `match` compiles to are written out in place.
An export may declare no axiom but Lean's three.
In env mode the theorems of Sylvanite.{TCB.Lib,Witness}.* are added, and with PINS_ALL those that
nothing uses or that are named _witness, and the definitions of Witness and Proof.Leak that nothing uses; source lines, the theorems that proofs in Solution cite and
instances that the source does not show are printed too.
-/
import LeanExport.Parse
import BuiltIn
import Lean
open Lean

structure Ctx where
  env : Name → Option ConstantInfo
  levels : List Name
  /-- The text will not be pinned, so what it uses must be named. -/
  code : Bool

structure St where
  seen : Std.HashMap Expr Nat := {}
  lines : Std.HashMap String Nat := {}
  text : String := ""
  uses : NameSet := {}

abbrev M := ReaderT Ctx (StateT St IO)

def find (n : Name) : M ConstantInfo := do
  let some c := (← read).env n | throw (.userError s!"pins: no constant {n}")
  return c

def line (s : String) : M Nat := modifyGet fun st =>
  match st.lines[s]? with
  | some i => (i, st)
  | none => (st.lines.size, { st with lines := st.lines.insert s st.lines.size, text := st.text ++ s ++ ";" })

def name (n : Name) : M String := do
  modify fun st => { st with uses := st.uses.insert n }
  return (repr n).pretty 100000

partial def level (ps : List Name) : Level → String
  | .zero => "0"
  | .succ l => s!"s{level ps l}"
  | .max a b => s!"m({level ps a},{level ps b})"
  | .imax a b => s!"i({level ps a},{level ps b})"
  | .param n => s!"p{ps.idxOf n}"
  | .mvar _ => "?"

/-- Translated code: the namespace of a crate other than code/ct, whose models are written by hand. -/
def translated (n : Name) : Bool :=
  let r := (privateToUserName n).getRoot.toString
  r == "sylvanite" || r.startsWith "sylvanite_" && r != "sylvanite_ct"

def isMatcher : Name → Bool
  | .str _ s => s.startsWith "match_" || s.startsWith "_sparseCasesOn_"
  | _ => false

/-- Numbers the distinct subterms in the order met; equal terms get equal text. -/
partial def term (e : Expr) : M Nat := do
  if let some i := (← get).seen[e]? then return i
  let ps := (← read).levels
  let head ← e.getAppFn'.constName?.mapM find
  let i ← match head, e with
    | some (.thmInfo _), _ => line "proof"
    | _, .mdata _ b => term b
    | _, .bvar i => line s!"v{i}"
    | _, .sort l => line s!"S{level ps l}"
    | _, .lit (.natVal n) => do discard (name ``Nat); line s!"n{n}"
    | _, .lit (.strVal s) => do discard (name ``String.ofList); discard (name ``Char.ofNat); line s!"t{s.quote}"
    | some c@(.defnInfo d), .const n us =>
      if isMatcher n && d.safety == .safe && (translated n || !(← read).code) then do
        line s!"m{← term (c.instantiateTypeLevelParams us)} {← term (c.instantiateValueLevelParams! us)}"
      else do line s!"c{← name n} {us.map (level ps)}"
    | _, .const n us => do line s!"c{← name n} {us.map (level ps)}"
    | _, .app f a => do line s!"a{← term f} {← term a}"
    | _, .lam _ t b _ => do line s!"l{← term t} {← term b}"
    | _, .forallE _ t b _ => do line s!"f{← term t} {← term b}"
    | _, .letE _ t v b _ => do line s!"e{← term t} {← term v} {← term b}"
    | _, .proj s k b => do line s!"j{← name s} {k} {← term b}"
    | _, _ => throw (.userError "pins: open term")
  modify fun st => { st with seen := st.seen.insert e i }
  return i

def constant (c : ConstantInfo) : M String := do
  let names (ns : List Name) := ns.mapM name
  let t ← term c.type
  let rest ← match c with
    | .defnInfo d => do pure s!"def {← term d.value} {repr d.safety}"
    | .inductInfo i => do pure s!"ind {i.numParams} {i.numIndices} {← names i.all} {← names i.ctors} {i.isUnsafe}"
    | .ctorInfo k => do pure s!"ctor {← name k.induct} {k.cidx} {k.numParams}"
    -- The kernel makes a recursor from its types.
    | .recInfo r => do pure s!"rec {← names r.all}"
    | .thmInfo _ => pure "thm"
    | .opaqueInfo _ => pure "opaque"
    | .axiomInfo _ => pure "axiom"
    | .quotInfo q => pure s!"quot {q.kind.ctorIdx}"
  return s!"{c.levelParams.length} {t} {rest}"

def axioms := [``propext, ``Classical.choice, ``Quot.sound]

def walk (env : Name → Option ConstantInfo) (module : Name → Name) (roots : List Name) : IO NameSet := do
  let out ← IO.getStdout
  let top := NameSet.ofList roots
  let mut seen : NameSet := {}
  -- The names for which kernels have built-in rules are pinned too. kernels.sh takes their list from lake comparator.
  let kernel := (axioms ++ builtIn).eraseDups.filter (env · |>.isSome)
  for n in kernel do out.putStrLn s!"kernel\t{n}"
  let mut todo := roots ++ kernel
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env n | throw (.userError s!"pins: no constant {n}")
    if n.toString.any Char.isWhitespace then throw (.userError s!"pins: white space in {n}")
    -- A translated function is given by its type alone; translated types and constants ("data") in full.
    -- So are its trace and simulator, which tools/Regen.lean generates again.
    let code := translated n && c.type.isForall && c.type.getForallBody.isAppOf `Aeneas.Std.Result ||
      translated (n.replacePrefix `Sylvanite.Leak.Of .anonymous) && !translated n && ["tr", "sim"].contains n.getString!
    let (last, st) ← (constant c).run ⟨env, c.levelParams, code⟩ |>.run {}
    let (t, st') ← if code then (term c.type).run ⟨env, c.levelParams, code⟩ |>.run {} else pure (0, {})
    let kind := if code then "code" else if translated n then "data" else if top.contains n then "theorem" else "def"
    let text := if code then s!"{st'.text}{t}" else st.text ++ last
    out.putStrLn s!"{kind}\t{n}\t{module n}\t{text}\t{" ".intercalate (st.uses.toList.map toString)}"
    todo := st.uses.toList ++ todo
  return seen

open Meta in
/-- The hidden arguments of e that are instances of library classes but not those that Lean finds by itself. -/
partial def oddInstances (ours : Name → Bool) (e : Expr) : MetaM (Array Expr) := do
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let rec go (e : Expr) : StateRefT (Array Expr) MetaM Unit := do
    if (← seen.get).contains e then return
    seen.modify (·.insert e)
    match e with
    | .app .. => unless ← isProof e do
        go e.getAppFn
        for a in e.getAppArgs, p in (← getFunInfoNArgs e.getAppFn e.getAppNumArgs).paramInfo do
          let t ← if p.isExplicit then pure a else withTransparency .all (whnf (← inferType a))
          let some c ← if p.isExplicit then pure none else isClass? t | go a; continue
          -- All instances of these for one type mean the same.
          if ours c || [``Decidable, `Fintype].contains c || (← isProof a) then go a; continue
          if (← seen.get).contains a then continue
          seen.modify (·.insert a)
          let found ← try synthInstance? t catch _ => pure none
          unless ← pure found.isSome <&&> isDefEq found.get! a do modify (·.push a)
    | .lam .. | .letE .. => lambdaLetTelescope e fun xs b => do
        for x in xs do
          go (← inferType x)
          if let some v := (← x.fvarId!.getDecl).value? (allowNondep := true) then go v
        go b
    | .forallE .. => forallTelescope e fun xs b => do (for x in xs do go (← inferType x)); go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()
  return (← (go e).run #[]).2

unsafe def main (args : List String) : IO Unit := do
  let (mode :: inputs, _ :: roots) := args.span (· != "--") | throw (.userError "usage: see tools/kernels/Pins.lean")
  let roots := roots.map String.toName
  if mode == "export" then
    let env ← LeanExport.parseStream (.ofHandle (← IO.FS.Handle.mk inputs.head! .read))
    for (n, c) in env.constMap do
      if c.isUnsafe || c.isPartial || c matches .axiomInfo _ && !axioms.contains n then
        throw (.userError s!"pins: {n} is an axiom, unsafe or partial")
    discard <| walk (env.constMap[·]?) (fun _ => .anonymous) (roots.filter env.constMap.contains)
    return
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (inputs.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let module (n : Name) := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!) |>.getD .anonymous
  let named := roots.filter env.contains
  let mut roots := named
  let all := (← IO.getEnv "PINS_ALL").isSome
  let mine := env.header.moduleNames.zip env.header.moduleData |>.filter fun (m, _) => all && m.getRoot == `Sylvanite
  let uses (d : ModuleData) : NameSet := Id.run do
    let mut a : NameSet := {}
    for c in d.constants do for u in c.getUsedConstantsAsSet do if u != c.name then a := a.insert u
    return a
  let mut used : NameSet := {}
  for t in mine.map fun (_, d) => Task.spawn fun _ => uses d do for u in t.get do used := used.insert u
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    IO.println s!"module\t{m}\t\t\t"
    let whole := [`Sylvanite.TCB.Lib, `Sylvanite.Witness].any (·.isPrefixOf m)
    if whole || all && m.getRoot == `Sylvanite then
      roots := (data.constants.toList.filter fun c => !c.name.isInternalDetail &&
        (c matches .thmInfo _ && (whole || !used.contains c.name || c.name.getString!.endsWith "_witness") ||
          c matches .defnInfo _ && all && [`Sylvanite.Witness, `Sylvanite.Proof.Leak].any (·.isPrefixOf m) && !used.contains c.name && !(`Sylvanite.Par).isPrefixOf c.name) &&
        (declRangeExt.find? env c.name).isSome).map (·.name) ++ roots
  let seen ← walk env.find? module roots
  for n in seen do
    if let some r := declRangeExt.find? env n then IO.println s!"span\t{n}\t{r.range.pos.line}\t{r.range.endPos.line}\t"
  let solution (n : Name) := (`Sylvanite.Solution).isPrefixOf (module n)
  for n in named.filter solution do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while true do
      let m :: rest := todo | break
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      let some c := env.find? m | continue
      if solution m then todo := c.getUsedConstantsAsSet.toList ++ todo
      else if c matches .thmInfo _ && !m.isInternalDetail then IO.println s!"from\t{n}\t{module m}\t{m}\t"
  -- Statements and definitions are read in their source, which does not show instances.
  let ours (n : Name) := [`Sylvanite, `Meta, `Standards].contains (module n).getRoot
  let odd (n : Name) : IO (Array String) := do
    let some c := env.find? n | return #[]
    unless ours n && !(`Sylvanite.Gen).isPrefixOf (module n) && !(`Sylvanite.Leak.Of).isPrefixOf n do return #[]
    let pp (a : Expr) := tryCatchRuntimeEx (withCurrHeartbeats (Meta.ppExpr a)) fun _ => pure f!"{a.getAppFn} .."
    let act : MetaM _ := (c.type :: if c matches .thmInfo _ then [] else c.value?.toList).toArray.flatMapM fun e => withCurrHeartbeats (oddInstances ours e) >>= (·.mapM pp)
    let (fs, _) ← act.run'.toIO
      { fileName := "", fileMap := default, options := maxRecDepth.set {} 100000, maxHeartbeats := 400000000, maxRecDepth := 100000 } { env }
    return fs.map fun s => s!"odd\t{n}\t{module n}\t{(s.pretty 1000).quote}\t"
  let tasks ← seen.toList.mapM fun n => IO.asTask (odd n)
  for t in tasks do for l in ← IO.ofExcept t.get do IO.println l
