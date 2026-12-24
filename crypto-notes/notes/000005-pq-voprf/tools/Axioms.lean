/-
lean --run Axioms.lean MODULE...: reads the modules under Sylvanite and Meta among these and their imports. It fails if a
declaration under Sylvanite depends on an axiom other than propext, Classical.choice and Quot.sound, or is itself an axiom,
opaque, unsafe or partial. Outside Gen it also refuses what can change how a statement reads: instances of library classes
other than those listed, and names that hide a name of the translated code, a qualified name of a library or a field of the
type that an abbreviation stands for, that lie in a namespace of a library, that look like the helpers of `match`, or that
lean/Meta adds under a name of the caller's choice. Of the modules of note 000014 it judges imports, instances and kinds of declarations. With WHOLE set, each line of tools/shadows.allow must be needed.
-/
import Lean
open Lean Meta

/-- Two modules may declare one theorem, and the import keeps one proof: `copies` holds all of them. -/
partial def visit (env : Environment) (copies : NameMap (List ConstantInfo)) (n : Name) : StateM (NameMap NameSet) NameSet := do
  if let some s := (← get).get? n then return s
  modify (·.insert n {})
  let some ci := env.find? n | return {}
  let mut s : NameSet := if (ci :: copies.getD n []).any (· matches .axiomInfo _) then ({} : NameSet).insert n else {}
  let extra := match ci with | .inductInfo i => i.ctors | _ => []
  for m in (ci :: copies.getD n []).flatMap (·.getUsedConstantsAsSet.toList) ++ extra do
    for a in (← visit env copies m).toList do s := s.insert a
  modify (·.insert n s)
  return s

/-- The class that a definition is an instance of, and the head of the class's last argument. -/
def classOf (ci : ConstantInfo) : MetaM (Name × Name) :=
  withTransparency .all <| forallTelescopeReducing ci.type (whnfType := true) fun _ b => do
    let b ← whnf b
    let head (e : Expr) := e.getAppFn.constName?.getD .anonymous
    return (head b, if b.isApp then head b.appArg!.eta else .anonymous)

/-- The monad is the one that its `pure` and `bind` give. -/
def plainMonad (ci : ConstantInfo) : MetaM Bool :=
  withTransparency .all <| forallTelescopeReducing ci.type (whnfType := true) fun xs b => do
    let i := mkAppN (mkConst ci.name (ci.levelParams.map mkLevelParam)) xs
    let m := (← whnf b).appArg!
    let p ← mkAppOptM ``Applicative.toPure #[m, ← mkAppOptM ``Monad.toApplicative #[m, i]]
    let q ← mkAppOptM ``Monad.toBind #[m, i]
    -- For an unknown type, so that no field comes from the instance itself.
    let d ← withLocalDeclD `m (← inferType m) fun k => do
      let e ← Elab.Term.TermElabM.run' do
        let k ← Elab.Term.exprToSyntax k
        let s ← `(fun (p : Pure $k) (q : Bind $k) => ({ pure := @Pure.pure _ p, bind := @Bind.bind _ q } : Monad $k))
        Elab.Term.withoutErrToSorry (Elab.Term.elabTerm s none) <* Elab.Term.synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars #[k] (← instantiateMVars e)
    return !d.hasExprMVar && (← isDefEq i (d.beta #[m, p, q]))

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => { module := m }) {} (loadExts := true)
  -- All instances of one of these classes for one type mean the same, or are not used in statements.
  let classes := [``Decidable, ``Inhabited, ``SizeOf, `Fintype]
  let ours (n : Name) := (env.getModuleIdxFor? n).any fun i => [`Sylvanite, `Meta].contains env.header.moduleNames[i]!.getRoot
  -- Lines: NAME may hide a library name, as may its members through it, and its file may write the last part of a generated name alone;
  -- "instance NAME" may be an instance, "field NAME" may hide a field, and "short WORD" may end any name.
  let listed ← IO.FS.lines "../tools/shadows.allow"
  let needed ← IO.mkRef ({} : Std.HashSet String)
  let waived (l : String) : IO Bool := do if listed.contains l then needed.modify (·.insert l); return true else return false
  let shadows := listed.filterMap fun l => if l.contains ' ' then none else some (l, l.toName)
  let hashes := [`sylvanite_core.Hasher, `sylvanite_core.HashState, `sylvanite_core.Perm, `Sylvanite.Hashing, `Sylvanite.Permuting]
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut first : Std.HashMap Name ConstantInfo := {}
  let mut copies : NameMap (List ConstantInfo) := {}
  for data in env.header.moduleData do
    for ci in data.constants do
      match first[ci.name]? with
      | some c => copies := copies.insert ci.name (ci :: copies.getD ci.name [c])
      | none => first := first.insert ci.name ci
  let mut crates : NameSet := {}
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Sylvanite.Gen).isPrefixOf m then
      for n in data.constNames do crates := crates.insert (privateToUserName n).getRoot
  let written (ci : ConstantInfo) := (declRangeExt.find? env ci.name).isSome && !isAuxRecursor env ci.name &&
    !isNoConfusion env ci.name && !ci matches .recInfo _ | .thmInfo _
  let mut roots : NameSet := {}  -- the namespaces of the libraries
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless [`Sylvanite, `Meta].contains m.getRoot do
      for n in data.constNames do unless n.isAtomic do roots := roots.insert n.getRoot
  let tolerated := listed.filterMap fun l => if l.startsWith "short " then some (l.drop 6).toName else none
  let mut used : NameSet := {}
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Sylvanite then
      for ci in data.constants do if written ci then used := used ++ ci.getUsedConstantsAsSet
  let last (n : Name) := if let .str _ s := n then s else ""
  let sized (n : Name) := ["abs", "post", "info", "code", "trace"].contains (last n) || (last n).startsWith "n" && ((last n).drop 1).isNat
  let made (n : Name) := sized n && n.getRoot == `Sylvanite && env.find? n matches some (.defnInfo _) && (declRangeExt.find? env n).isNone
  let two (n : Name) := Name.mkStr (.mkSimple (last n.getPrefix)) (last n)
  let twos := env.constants.fold (init := ({} : NameSet)) fun a n _ =>
    if sized n && !made n && ![`Sylvanite.Leak.Bound, `Sylvanite.Leak.Bounds].any (·.isPrefixOf n) then a.insert (two n) else a
  let mut armed : NameSet := {}  -- the modules that reach a command of lean/Meta
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Meta && m != `Meta.Num || data.imports.any (armed.contains ·.module) then armed := armed.insert m
  -- A definition without a source is one that Lean derives, or has a name that only a generator of lean/Meta gives.
  -- Its last two parts are those of no other name, and a dot cannot reach it.
  let traces := ["tr", "sim", "dec", "given", "with", "calling"]
  let sourceless (m : Name) (ci : ConstantInfo) (n : Name) : Bool :=
    let (m, p, s) := (m.replacePrefix `Sylvanite.Proof `Sylvanite, n.getPrefix, last n)
    let up := env.find? ci.name.getPrefix
    let numbered := s.startsWith "n" && (s.drop 1).isNat
    if ci.type.isProp then s == "_default" && env.isProjectionFn ci.name.getPrefix  -- the default of a field
    else if (`Sylvanite.Leak.Of).isPrefixOf n then traces.contains s || isMatcherCore env ci.name || s == "splitter" || s.startsWith "_"
    else if sized n then
      (if numbered then p == m ++ `pred || p == m ++ `rel else up.all (· matches .thmInfo _) || s == "abs" && p.getPrefix == m ++ `pred) && !twos.contains (two n)
    else isAuxRecursor env ci.name || isNoConfusion env ci.name || isMatcherCore env ci.name || s.startsWith "_" ||
      s == "splitter" && isPrivateName ci.name || s == "go" && isAuxRecursor env ci.name.getPrefix ||
      s == "default" && Meta.isInstanceCore env ci.name.getPrefix || up.any (· matches .inductInfo _) &&
      ["ctorElimType", "ctorIdx", "toCtorIdx", "noConfusionType", "ofNat", "proxyType", "proxyTypeEquiv"].contains s
  let mut memo : NameMap NameSet := {}
  let mut bad := 0
  let mut count := 0
  -- The files of note 000014 import each other only, and their instances of other classes than their own are listed.
  let standard (m : Name) := [`Standards, `Forms].contains m.getRoot
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless standard m do continue
    let theirs (n : Name) := (env.getModuleIdxFor? n).any fun i => standard env.header.moduleNames[i]!
    for e in instanceExtension.ext.getModuleEntries env (env.getModuleIdx? m).get! do
      let e := match e with | .global e | .scoped _ e => e
      let own := if let some (DiscrTree.Key.const n _) := e.keys[0]? then theirs n || n == ``SizeOf else false
      unless e.globalName?.any theirs && (own || (← waived s!"instance {e.globalName?.getD .anonymous}")) do
        bad := bad + 1
        IO.println s!"{m}: {e.val}: an instance in note 000014 (tools/shadows.allow)"
    if data.imports.any (fun i => i.module.getRoot != `Init && !standard i.module) ||
        data.constants.any (fun ci => !ci.name.isInternal && (ci.isUnsafe || ci.isPartial) || ci matches .opaqueInfo _ | .axiomInfo _) then
      bad := bad + 1
      IO.println s!"{m}: an import from elsewhere, an axiom, or unsafe, partial or opaque"
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless [`Sylvanite, `Meta].contains m.getRoot do continue
    for i in data.imports do
      unless [`Init, `Mathlib, `Aeneas, `Standards, `Forms, `Sylvanite].contains i.module.getRoot || m.getRoot == `Meta && [`Lean, `Meta].contains i.module.getRoot
          || i.module.getRoot == `Meta && [`Sylvanite.Proof.Leak, `Sylvanite.TCB.Traces].any (·.isPrefixOf m) || i.module == `Meta.Num do
        bad := bad + 1
        IO.println s!"{m} imports {i.module}"
    -- What instance search sees, whatever abbreviation the type of the instance is written with.
    for e in instanceExtension.ext.getModuleEntries env (env.getModuleIdx? m).get! do
      let e := match e with | .global e | .scoped _ e => e
      let key (i : Nat) := if let some (DiscrTree.Key.const n _) := e.keys[i]? then n else .anonymous
      if !e.globalName?.any ours then
        bad := bad + 1
        IO.println s!"{m}: {e.val}: a definition of a library made an instance"
      else if [`Sylvanite.Leak.Obs, `Sylvanite.Leak.Filler, `Sylvanite.Leak.Word].contains (key 0) && m != `Sylvanite.Spec.Leak.Prim then
        bad := bad + 1
        IO.println s!"{m}: {e.val}: an instance of {key 0} outside Spec/Leak/Prim"
      else if [``Monad, ``Inhabited].contains (key 0) && !ours (key 1) then
        unless ← waived s!"instance {e.globalName?.getD .anonymous}" do
          bad := bad + 1
          IO.println s!"{m}: {e.val}: an instance for a type of a library (tools/shadows.allow)"
    for ci in data.constants do
      -- The compiler's own copies of recursive definitions; no theorem can mention them.
      if ci.name.isInternal && (ci.isUnsafe || ci.isPartial) then continue
      if !(ci matches .thmInfo _) && !(`Sylvanite.Gen).isPrefixOf m then
        let n := (privateToUserName ci.name).eraseMacroScopes
        let ((c, arg), _) ← (classOf ci).run'.toIO { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
        let tails := (List.range n.components.length).map fun k => (n.components.drop k).foldl Name.appendCore .anonymous
        if ci matches .defnInfo _ && isClass env c && (!ours c || c == `Sylvanite.Final.QRed) && (!classes.contains c || (`Sylvanite.TCB.Model).isPrefixOf m) && !((c == ``Monad || m.getRoot == `Meta) && ours arg) then
          unless ← waived s!"instance {n}" do
            bad := bad + 1
            IO.println s!"{m}: {ci.name}: an instance of {c} (tools/shadows.allow)"
        if ci matches .defnInfo _ && c == ``Monad && m.getRoot != `Meta then
          unless (← (plainMonad ci).run'.toIO { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env }).1 do
            bad := bad + 1
            IO.println s!"{m}: {ci.name}: a monad with its own map or seq"
        if ci matches .defnInfo _ && m.getRoot != `Meta && armed.contains m && (declRangeExt.find? env ci.name).isNone && !sourceless m ci n then
          bad := bad + 1
          IO.println s!"{m}: {ci.name}: a definition without a source, under a name that is not its generator's"
        if n.components.contains `Of && traces.contains (last n) && !(`Sylvanite.Leak.Of.shake).isPrefixOf ci.name &&
            (!(`Sylvanite.Leak.Of).isPrefixOf ci.name || (declRangeExt.find? env ci.name).isSome) then
          bad := bad + 1
          IO.println s!"{m}: {ci.name}: a name of lean/Meta"
        -- A file whose definitions use such a name does not write its last part alone.
        if armed.contains m && m.getRoot != `Meta && !made ci.name then
          for u in ci.getUsedConstantsAsSet.toList do
            if made u then
              let text ← IO.FS.readFile (modToFilePath "." m "lean")
              if (text.splitToList fun c => !(isIdRest c || c == '.')).contains (last u) then
                unless ← waived s!"{n}" do
                  bad := bad + 1
                  IO.println s!"{m}: {ci.name}: write more than the last part of {u}"
        if written ci && m.getRoot != `Meta then
          -- The types that n.getPrefix unfolds to.
          let below : MetaM (List Name) := do
            let some (.defnInfo d) := env.find? ci.name.getPrefix | return []
            unless d.type.getForallBody.isSort && !d.type.getForallBody.isProp do return []
            lambdaTelescope d.value fun _ b => do
              let mut e := b
              let mut heads := []
              repeat
                e ← whnfCore e
                heads := e.getAppFn.constName?.toList ++ heads
                let some e' ← unfoldDefinition? e | break
                e := e'
              return heads
          let (us, _) ← below.run'.toIO { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
          if us.any (fun u => env.contains (u.str (last n))) then
            unless ← waived s!"field {n}" do
              bad := bad + 1
              IO.println s!"{m}: {ci.name} hides a field (tools/shadows.allow)"
          if !n.isAtomic && roots.contains n.getRoot || ["match_", "_sparseCasesOn_"].any ((last n).startsWith ·) then
            bad := bad + 1
            IO.println s!"{m}: {ci.name} lies in a namespace of a library or is named like a helper of match"
        -- A library's name may be used again only if no definition here uses it, and it is short or a member of such a type.
        let hides (t : Name) := (t :: getAliases env t false).any fun u => env.contains u && !ours u &&
          (used.contains u || t.getNumParts > 2 || t.getNumParts == 2 && !(env.contains n.getPrefix && env.contains t.getPrefix))
        for t in tails do if tolerated.contains t && t != n && written ci && m.getRoot != `Meta && hides t then needed.modify (·.insert s!"short {t}")
        let found := tails.filter fun t => crates.toList.any (fun r => env.contains (r.appendCore t)) ||
          t != n && (env.contains t && crates.contains t.getRoot || written ci && m.getRoot != `Meta && !tolerated.contains t && hides t)
        unless found.isEmpty do
          match shadows.find? fun (_, s) => s.isPrefixOf n && found.all (·.getNumParts > n.getNumParts - s.getNumParts) with
          | some (l, _) => needed.modify (·.insert l)
          | none =>
            bad := bad + 1
            IO.println s!"{m}: {ci.name} hides a name of the translated code or of a library (tools/shadows.allow)"
      if m.getRoot == `Meta then continue
      count := count + 1
      let (s, memo') := ((ci.name :: ci.getUsedConstantsAsSet.toList).mapM (visit env copies)).run memo
      memo := memo'
      let extra := (s.flatMap (·.toList)).eraseDups.filter (!ok.contains ·)
      -- A global hash instance would silently fix statements to it.
      if Meta.isInstanceCore env ci.name && !env.isProjectionFn ci.name && hashes.contains
          (ci.type.getForallBody.getAppFn.constName?.getD .anonymous) && !(`sylvanite_core.Shipped).isPrefixOf ci.name then
        bad := bad + 1
        IO.println s!"{m}: {ci.name}: a global instance of the hash layer"
      -- Code at the library's hash beside an unknown hash would print like code at the unknown hash.
      let read := ci.type.getUsedConstants ++ (if let .defnInfo d := ci then d.value.getUsedConstants else #[])
      if read.any (`sylvanite_core.Shipped).isPrefixOf && (ci.type.find? fun
          | .forallE _ t _ .instImplicit => t.getAppFn.isConstOf `Sylvanite.Hashing
          | _ => false).isSome then
        bad := bad + 1
        IO.println s!"{m}: {ci.name}: the shipped hash beside a parameter Hashing"
      if !extra.isEmpty || ci.isUnsafe || ci.isPartial || ci matches .opaqueInfo _ | .axiomInfo _ then
        bad := bad + 1
        if bad ≤ 40 then IO.println s!"{m}: {ci.name}: axioms {extra}, or unsafe, partial or opaque"
  if (← IO.getEnv "WHOLE").isSome then
    for l in listed do
      unless (← needed.get).contains l do
        bad := bad + 1
        IO.println s!"tools/shadows.allow: {l} is not needed"
  IO.println s!"axioms: {count} declarations checked, {bad} refused"
  return if bad == 0 then 0 else 1
