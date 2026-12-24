/-
lean --run Syntax.lean imports FILE...                   prints the imports of each file
lean --run Syntax.lean ALLOW LIBRARY... -- RULE... -- FILE...   (run by tools/syntax.py)
Parses the files with Lean's own parser over the library modules that they import, and runs nothing that they define. It refuses
syntax, attributes and options that ALLOW does not list, so that building the files runs no code of the project.
Each RULE is the grammar of a command of lean/Meta. With ALLOW = list, it prints what the files use.
-/
import Lean
open Lean Elab Command Parser

/-- What the file uses, each with its position. -/
partial def uses (src : String) (s : Syntax) : StateM (Array (String × Syntax)) Unit := do
  let use (k : String) := modify (·.push (k, s))
  match s with
  | .atom _ a =>
    -- A token that ends inside a word could be read as two over other imports.
    if let some p := s.getTailPos? then
      if isIdRest a.back && !"?!'".contains a.back && isIdRest (p.get src) && !p.atEnd src then use s!"token {a} ends inside a word"
  | .ident _ _ n _ =>
    for c in n.components.map (·.toString (escape := false)) do
      if ["Lean", "Qq", "by_elabq", "run_tacq", "IO", "EIO", "BaseIO", "EST", "autoParam", "lcProof"].contains c || c.startsWith "unsafe" || c.startsWith "_auto" then use s!"name {c}"
  | .missing => use "syntax error"
  | .node _ k args =>
    if k == ``Attr.simple then use s!"attribute {s[0].getId}"
    else if k == ``Term.doubleQuotedName || k == ``Term.quotedName then use "name literal"
    else if !k.components.contains `MetaRule && k.getRoot != `token then use (toString k)
    -- `let rec` and `where` record a place in the source for a name, which a command of lean/Meta could then define.
    if k == ``Term.letRecDecl then
      let n := ((s[2].find? (·.isIdent)).getD .missing).getId
      let w := n.toString (escape := false)
      if !n.isAtomic || ["tr", "sim", "dec", "given", "with", "calling", "abs", "post", "info", "code", "trace"].contains w || (w.drop 1).isNat then use s!"local definition {n}"
    if k == ``Command.in then use s!"{s[0].getKind} in"
    if [``Command.set_option, ``Term.set_option, ``Tactic.set_option].contains k then
      use s!"option {s[1].getId.getRoot}"
      if (s.getArgs.extract 2 4).any (·.isStrLit?.isSome) then use "option with a text"
    if [``Tactic.posConfigItem, ``Tactic.negConfigItem, ``Tactic.valConfigItem].contains k then use s!"config {s[1].getId}"
    -- Values of configurations are evaluated.
    if k == ``Tactic.valConfigItem && s[1].getId != `disch && s[1].getId != `discharger then
      let value (v : Syntax) := v.isNatLit?.isSome || [`true, `false].contains v.getId
      unless value s[3] || s[3].isOfKind ``Term.structInst && s[3][1].isNone && s[3][2][0].getSepArgs.all (fun f =>
        f[0][0].getId != `native && f[1][2].isOfKind ``Term.structInstFieldDef && value f[1][2].getArgs.back!) do use "computed configuration"
    if k == ``Command.macro && !s[8][3][0].isOfKind ``Tactic.quot || s.isAnyAntiquot && !(s.isAntiquot && s.getAntiquotTerm.isIdent) then
      use "macro that computes"
    args.forM (uses src)

def run (text : String) : CommandElabM Unit := do
  match runParserCategory (← getEnv) `command text with
  | .ok c => elabCommand c
  | .error e => throwError e

/-- Only what changes the grammar. Namespaces of the project are unknown here and hold no syntax. -/
def scope (c : Syntax) : CommandElabM Unit := do
  let k := c.getKind
  if [``Command.namespace, ``Command.section, ``Command.end].contains k then elabCommand c
  else if k == ``Command.open then
    let d := c[1]
    let simple := d.isOfKind ``Command.openSimple
    let ids := if simple then d[0].getArgs else if d.isOfKind ``Command.openScoped then d[1].getArgs
      else if d.isOfKind ``Command.openHiding then #[d[0]] else #[]
    for id in ids do
      for ns in ← resolveNamespaceCore id.getId (allowEmpty := true) do
        activateScoped ns
        unless d.isOfKind ``Command.openScoped do modifyScope fun s => { s with openDecls := .simple ns [] :: s.openDecls }
  else if k == ``Command.notation || k == ``Command.macro then
    let some word := c.find? (·.isStrLit?.isSome) | return
    run s!"local syntax (name := MetaRule.{repr (c.getPos?.getD 0).byteIdx |>.pretty |> ("n" ++ ·)}) {word.isStrLit?.get!.quote} {if k == ``Command.macro then "ident : tactic" else ": term"}"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if let "imports" :: files := args then
    for f in files do
      IO.println s!"{f} {" ".intercalate ((← parseImports' (← IO.FS.readFile f) f).imports.toList.map (toString ·.module))}"
    return 0
  let [allow :: libs, rules, files] := args.splitOn "--" | return 2
  let allowed := Std.HashSet.ofArray (← if allow == "list" then pure #[] else IO.FS.lines allow)
  enableInitializersExecution
  let env ← importModules (libs.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let step (env : Command.State) (file : String) (map : FileMap) (x : CommandElabM Unit) : IO State := do
    let st ← IO.mkRef env
    (x { fileName := file, fileMap := map, snap? := none, cancelTk? := none } st).toIO fun _ => .userError s!"{file}: scope"
    st.get
  let start ← step (mkState (env.setMainModule `_syntax)) "" default (rules.zipIdx.forM fun (r, i) => run s!"syntax (name := MetaRule.r{i}) {r}")
  let mut bad := 0
  for f in files do
    let src ← IO.FS.readFile f
    let input := mkInputContext src f
    let (h, at0, log) ← parseHeader input
    if log.hasErrors || HeaderSyntax.isModule h || headerToImports h != (← parseImports' src f).imports then throw (.userError s!"{f}: header")
    let mut (ps, st) := (at0, start)
    let mut seen : Std.HashSet String := {}
    repeat
      let s := st.scopes.head!
      let (c, ps', log) := parseCommand input { env := st.env, options := s.opts, currNamespace := s.currNamespace, openDecls := s.openDecls } ps {}
      ps := ps'
      let found := (uses input.inputString c).run #[] |>.2
      for m in log.toList do IO.println (← m.toString)
      for (u, stx) in found ++ (if log.hasErrors then #[("syntax error", c)] else #[]) do
        unless allowed.contains u || seen.contains u || u == "Lean.Parser.Term.sorry" && f.startsWith "Challenge/" do
          seen := seen.insert u; bad := bad + 1
          IO.println s!"{f}:{(input.fileMap.toPosition (stx.getPos?.getD 0)).line}: {u}"
      if c.isOfKind ``Command.eoi then break
      st ← step st f input.fileMap (scope c)
      if st.messages.hasErrors then throw (.userError s!"{f}: scope")
  return if bad == 0 || allow == "list" then 0 else 1
