import NistP.Small.Check.SeamLanes
import NistP.Small.Check.Pairs
import Isa.Word.Text
/-! seamc FIELD SWITCHES DUMP DIR PARTS OUT [check | polish]: the word functions of the parts (PARTS.c, PARTS.jobs); a trial of the checks, or of the polishing of one function. Not trusted. -/
open NistP.Edge NistP.Edge.Sym Isa Isa.Sym NistP.Word Isa.Word NistP.Small

/-- ONCE_COMB, table, ONCE_KEY, ONCE_G, pick, ONCE_G_SUM, with functions outside for the runs. -/
def trial (D : Dump) (F : Seam.Field) : String :=
  let go (i : Nat) (tables : String) := let r := D.run i
    s!"\{ uint64_t a[{r.nArg}], b[{1 + r.memOut.length}]; for (int i = 0; i < {r.memIn.length}; i++) a[i] = m[in{i}[i]];
  for (int i = 0; i < {r.tables}; i++) a[{r.memIn.length} + i] = {tables}[i];
  fastp_machine{i}(a, b); for (int i = 0; i < {r.memOut.length}; i++) m[out{i}[i]] = b[1 + i]; }\n"
  let s := (D.comb 0).shape
  String.join ([10, 6, 11, 7].map fun i => Text.array s!"in{i}" (D.run i).memIn ++ Text.array s!"out{i}" (D.run i).memOut ++ s!"void fastp_machine{i}(const uint64_t *a, uint64_t *b);\n") ++
  s!"void fastp_trial(const uint64_t *in, uint64_t *out) \{ uint64_t m[MEMORY], t[{Seam.words D 2}]; for (int i = 0; i < 700; i++) m[i] = in[i]; for (int i = 0; i < {(D.run 10).memIn.length}; i++) m[in10[i]] = in[in10[i]];\n" ++
  go 10 "t" ++ String.join ((List.range (Seam.pieces D 2).length).map fun k => s!"fastp_tables2_{k}(m, t);\n") ++ go 6 "t" ++ go 11 "t" ++
  String.join ((List.range s.count).map fun i => s!"fastp_pick{2 * s.count + i}(m, in + {memoryWords + (D.comb 0).at'.getD (i / 2 + i % 2 * (s.count / 2)) 0});\n") ++ go 7 "t" ++
  s!"out[0] = m[{slot 18}]; }\n"

def main (args : List String) : IO UInt32 := do
  let name :: sw :: dump :: dir :: parts :: out :: more := args | return 2
  let D := Dump.parse (← IO.FS.readFile dump)
  let F := Seam.field name
  let files ← [F.file, "machine.h", "fastp.h", "words.h"].mapM fun (n : String) => do pure (n, ← IO.FS.readFile s!"{dir}/{n}")
  let sys ← ["builtin.h", "stddef.h", "stdint.h", "string.h"].mapM fun (n : String) => do pure (s!"<{n}>", ← IO.FS.readFile s!"NistP/Edge/include/{n}")
  let other ← if name == "words384" && !more.isEmpty then do pure [("neon.c", ← IO.FS.readFile s!"{dir}/neon.c")] else pure []      -- its table
  let P := (← IO.ofExcept (C.reading (C.switches sw) (("driver.c", Seam.driver D F ++ (← IO.FS.readFile (parts ++ ".c"))) :: other ++ files ++ sys) (1 + other.length))).prog
  let (names, js) := Text.parseJobs (← IO.FS.readFile (parts ++ ".jobs"))
  let js := if other.isEmpty then js else js.map fun j => { j with sum := { j.sum with name := "driver.c:" ++ j.sum.name } }
  let T := js.map fun j => (extract (Seam.base P) [] j.sum).bind (flatten .nil 0)
  for (n, f) in names.zip T do if f.isNone then IO.println s!"FAILED {n}"
  IO.FS.writeFile out (String.join ((names.zip T).zipIdx.map fun ((n, f), i) => fnText i n (f.getD default)))
  if more.isEmpty then return 0
  if more == ["polish"] then
    let Q := (← IO.ofExcept (C.reading (C.switches sw) (("driver.c", Seam.driver D F ++ trial D F) :: files ++ sys))).prog
    let A := Seam.aids D F.split (T.map (·.getD default)) 0
    let sums : List Sum := [10, 6, 11, 7].map fun i => ⟨s!"fastp_machine{i}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (D.run i).nArg, false⟩, ⟨8, 8 * (1 + (D.run i).memOut.length), true⟩], false, false, 1000 + i, none⟩
    let u : Sum := ⟨"fastp_trial", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (memoryWords + Seam.words D 0), false⟩, ⟨8, 8, true⟩], false, false, 0, none⟩
    let t0 ← IO.monoMsNow
    let some g := pathFn (pathEnv Q smallRules sums u []) u 1000000 | IO.println "no function"; return 1
    let h := Seam.polish D 0 (fun f => if f ≥ 1000 then some (f - 1000) else none) (fun _ => memoryWords) g
    IO.println s!"{g.body.length} {h.body.length} same {sameFn (pickTable (fun _ => true) (A.map some) 0) 3 g h}"
    IO.println s!"  {(← IO.monoMsNow) - t0} ms"
    return 0
  IO.println s!"named {F.named P} flip {Seam.flipOk T D.form.limbs}"
  for i in [0:3] do
    IO.println s!"  {(extract (Seam.base P) [] (Seam.tablesSum D i 0 0)).isSome}"
  let t0 ← IO.monoMsNow
  IO.println s!"all: {Seam.allOk D F P T} {(extract (Seam.base P) [] (Seam.pickSum D 0 0)).isSome}"
  IO.println s!"  {(← IO.monoMsNow) - t0} ms"
  return 0
