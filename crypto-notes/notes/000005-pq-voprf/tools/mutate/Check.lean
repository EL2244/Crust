/-
check JOB: checks mutants of one translated item against some theorems of one module.
JOB is JSON: module, source (its file), lines (of the theorems to check), build (the project's oleans), overlay (a scratch
directory), strip (modules to import without the item), names (of the item), beats (maxHeartbeats), mutants (files that define the item anew).
Other theorems of the module keep their statements and lose their proofs. Prints one line for each mutant.
-/
import Lean
open Lean Elab

/-- The item and what Lean derived from it. Matchers and nested proofs stay, since other items may share them. -/
def ofItem (names : Array Name) (n : Name) : Bool :=
  let u := privateToUserName n
  names.contains u || names.any (·.isPrefixOf u) && !u.components.any fun c =>
    let s := c.toString (escape := false); s.startsWith "match_" || s.startsWith "_proof_"

partial def link (build overlay : System.FilePath) : IO Unit := do
  IO.FS.createDirAll overlay
  discard <| IO.Process.run { cmd := "cp", args := #["-rs", (build / "Sylvanite").toString, overlay.toString] }

partial def noProof (stx : Syntax) : Syntax :=
  let k := stx.getKind
  if k == ``Parser.Command.theorem || k == `lemma then
    let i := if k == `lemma then 1 else 0
    let d := if i == 1 then stx[1] else stx
    let hole := mkNode ``Parser.Command.declValSimple #[mkAtom ":=", mkNode ``Parser.Term.sorry #[mkAtom "sorry"],
      mkNode ``Parser.Termination.suffix #[mkNullNode, mkNullNode], mkNullNode]
    -- simp treats a theorem proved by rfl differently.
    let d := if d[3][1].isIdent then d else d.setArg 3 hole
    if i == 1 then stx.setArg 1 d else d
  else if k == ``Parser.Command.declaration || k == ``Parser.Command.in then stx.setArgs (stx.getArgs.map noProof)
  else stx

/-- Elaborates the text up to line last and returns the state, or the first error. -/
partial def run (file text : String) (st : Command.State) (keep : Nat → Nat → Bool) (last : Nat) :
    IO (Except String Command.State) := do
  let input := Parser.mkInputContext text file
  let (_, ps, _) ← Parser.parseHeader input
  let rec go (ps : Parser.ModuleParserState) (st : Command.State) : IO (Except String Command.State) := do
    let scope := st.scopes.head!
    let pctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd, ps', msgs) := Parser.parseCommand input pctx ps {}
    if Parser.isTerminalCommand cmd then return .ok st
    let a := (input.fileMap.toPosition (cmd.getPos?.getD 0)).line
    let b := (input.fileMap.toPosition (cmd.getTailPos?.getD 0)).line
    if a > last then return .ok st
    let ref ← IO.mkRef { st with messages := msgs }
    let ctx : Command.Context := { fileName := file, fileMap := input.fileMap, cmdPos := ps.pos, snap? := none, cancelTk? := none }
    discard <| EIO.toIO (fun _ => IO.userError "exception") <| (Command.elabCommandTopLevel (if keep a b then cmd else noProof cmd)) ctx ref
    let st ← ref.get
    for m in st.messages.toList do
      if m.severity == .error then return .error s!"{a} {((← m.data.toString).replace "\n" " ").take 160}"
    go ps' st
  go ps st

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let job ← IO.ofExcept (Json.parse (← IO.FS.readFile args.head!))
  let str (k : String) : IO String := IO.ofExcept (job.getObjValAs? String k)
  let strs (k : String) : IO (Array String) := IO.ofExcept (job.getObjValAs? (Array String) k)
  let lines ← IO.ofExcept (job.getObjValAs? (Array Nat) "lines")
  let names := (← strs "names").map String.toName
  let build : System.FilePath := ← str "build"
  let overlay : System.FilePath := ← str "overlay"
  unless ← overlay.pathExists do
    link build overlay
    for m in ← strs "strip" do
      let (d, _) ← readModuleData (modToFilePath build m.toName "olean")
      let cs := d.constants.filter (!ofItem names ·.name)
      let f := modToFilePath overlay m.toName "olean"
      IO.FS.removeFile f
      saveModuleData f m.toName { d with constants := cs, constNames := cs.map (·.name), extraConstNames := d.extraConstNames.filter (!ofItem names ·) }
  searchPathRef.modify (overlay :: ·)
  let source ← str "source"
  let text ← IO.FS.readFile source
  let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext text source)
  enableInitializersExecution
  let opts := ({} : Options).setBool `autoImplicit false |>.setBool `relaxedAutoImplicit false |>.setBool `Elab.async false
    |>.setBool `linter.all false |>.set `maxHeartbeats (← IO.ofExcept (job.getObjValAs? Nat "beats"))
  let env ← importModules (headerToImports header) opts (loadExts := true)
  let env := env.setMainModule (← str "module").toName
  let out ← IO.getStdout
  for f in ← strs "mutants" do
    let t ← IO.monoMsNow
    let r ← match ← run f (← IO.FS.readFile f) (Command.mkState env {} opts) (fun _ _ => true) 1000000 with
      | .error e => pure s!"gen {e}"
      | .ok st => match ← run source text st (fun a b => lines.any fun l => a ≤ l && l ≤ b) (lines.foldl max 0) with
        | .error e => pure s!"broken {e}"
        | .ok _ => pure "pass"
    out.putStrLn s!"{f}\t{(← IO.monoMsNow) - t}\t{r}"
    out.flush
  return 0
