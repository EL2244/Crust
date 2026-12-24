import Lean
/-! usage: lake env lean --run Test/Names.lean

Compares the prose with the Lean files and the paper. It fails unless all of the following hold.

1. Each name in backticks in `README.md` and `../SOUNDNESS.md` and each argument of `\lean` in the paper is the end of
   the name of a constant, a file or folder, a label of the paper, or one of `words`. So is each label and each name with
   two capitals in backticks in `../README.md` and in the comments of `Selection/Spec`.
2. `README.md` names every closed proposition of `Selection/Spec`, and gives their number and those of the written
   changes and of the survivors. -/
open Lean System

def words : List String :=
  ["JOBS", "ONLY", "elan", "Init", "mutants", "sorry", "native_decide", "decide", "build", "audit", "basis", "lock", "controls", "replay",
   "kernels", "audit/spec", "audit/names", "vectors/lean", "vectors/rust", "mutants/lean"]

/-- The pieces between `left` and `right`. -/
def between (text left right : String) : List String :=
  ((text.splitOn left).drop 1).map fun s => (s.splitOn right).head!

def inBackticks (text : String) : List String :=
  let lines := (text.splitOn "\n").filter fun l => !l.startsWith "    " && !l.startsWith "```"
  lines.flatMap fun l => ((l.splitOn "`").zipIdx.filter (·.2 % 2 == 1)).map (·.1)

def isName (s : String) : Bool := !s.isEmpty && s.all fun (c : Char) => c.isAlphanum || "._/:-'".contains c

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Selection.Solution }] {} (loadExts := false)
  let mut known : Std.HashSet String := .ofList words
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    for c in d.constNames do
      if m.getRoot == `Init then known := known.insert c.toString else
      let parts := c.components.map toString
      for i in [0:parts.length] do known := known.insert (".".intercalate (parts.drop i))
  let read (f : FilePath) := IO.FS.readFile f
  let files (dir : FilePath) (ext : String) : IO (List FilePath) := do
    pure ((← dir.walkDir).toList.filter (·.extension == some ext))
  let paper ← (← files "../tex" "tex").mapM read
  for text in paper do for l in between text "\\label{" "}" do known := known.insert l
  let compound (s : String) := s.contains ':' || s.endsWith ".lean" ||
    s.front.isUpper && (s.drop 1).any Char.isUpper && s.any Char.isLower && !s.contains '_'
  let readme := inBackticks (← read "README.md")
  let mut cited := [("README.md", readme), ("../SOUNDNESS.md", inBackticks (← read "../SOUNDNESS.md")),
    ("../README.md", (inBackticks (← read "../README.md")).filter compound),
    ("../tex", paper.flatMap fun t => (between t "\\lean{" "}").flatMap fun s => s.splitOn ", ")]
  for f in ← files "Selection/Spec" "lean" do
    let text ← read f
    cited := (f.toString, ((between text "/-" "-/").flatMap inBackticks).filter compound) :: cited
  let mut failures := 0
  let mut count := 0
  for (place, names) in cited do
    for s in names.filter isName do
      count := count + 1
      let paths := [".", "..", "Selection", "Selection/Spec", "Test"].flatMap fun d => [s!"{d}/{s}", s!"{d}/{s}.lean"]
      unless known.contains s || (← paths.anyM fun p => (FilePath.mk p).pathExists) do
        IO.println s!"FAIL {place} cites {s}"
        failures := failures + 1
  let statements := (env.header.moduleNames.zip env.header.moduleData).flatMap fun (m, d) =>
    if (`Selection.Spec).isPrefixOf m then (d.constants.filter (·.type.isProp)).map (·.name.toString) else #[]
  let rows (f : FilePath) := do pure ((← IO.FS.lines f).filter (!·.startsWith "#")).toList
  let changes := ((← rows "mutants.txt").map fun l => (l.splitOn "\t")[1]!).eraseDups.length
  for number in [s!"{statements.size} statements", s!"{changes} changes", s!"{(← rows "survivors.txt").length} others"] do
    unless ((← read "README.md").splitOn number).length > 1 do
      IO.println s!"FAIL README.md does not say {number}"
      failures := failures + 1
  for s in statements do
    unless readme.any fun r => s.endsWith ("." ++ r) do
      IO.println s!"FAIL README.md does not name {s}"
      failures := failures + 1
  IO.println s!"{count} names resolved"
  return if failures == 0 then 0 else 1
