import Small.ToolMain
import MoulinBinary.Glue
/-! Tool: the binary with entries that keep the store. No theorem uses it. -/
namespace Small.Tool
open Threshold Threshold.Processor
open Lang Ir

/-- The binary of the entries U, with the code vecs for some procedures, and with entries that keep pub and sec. -/
def buildK (x86 loud : Bool) (vecs : Cfg → Proc → Option (Fn × (Dyn → Processor.K Unit))) (U : List Proc) : Except String (Built × List (Nat × EntryInfo)) := do
  let T := if x86 then X64.target else A64.target
  let (src, hs) := closure U
  let (E, L) := (src.E, src.L ++ src.H.filter fun h => (src.L.lookup h.1).isNone)
  let tables := ((L.map (·.2) ++ U).flatMap (·.tables)).foldl (fun l t => if l.any (·.name == t.name) then l else l ++ [t]) []
  let pad (n : Nat) (least : Nat) := (n + least + 15) / 16 * 16
  let mut parts : Array (Nat × Nat) := #[]
  let mut names : Array String := #[]
  let mut tabs := []
  let mut tabAt := []
  let mut pos := 0
  for t in tables do
    let n := pad (t.data.size * nb t.w) 0
    tabs := tabs ++ [(key t.name, parts.size)]; tabAt := tabAt ++ [(key t.name, pos)]
    parts := parts.push (n, number' t.data.toList t.w.bits); names := names.push t.name; pos := pos + n
  let fns := E ++ L.filter fun (_, p) => !inline p.head p.body
  let fnOf' (gap : List (Nat × Nat)) (f : Nat) (p : Proc) : Except String Fn :=
    let C : Cfg := ⟨x86, tabAt, gap, fun _ => none⟩
    let C := if (src.H.lookup f).isSome then C else { C with vec := vecs C }
    match (if (E.lookup f).isSome then (lowFn C true p).map (·.1) else fnOf C p) with
    | some q => pure q
    | none => throw s!"{p.head.name}: the lowering fails"
  let wide := fns.map fun (f, _) => (f, 2048)
  let mut gap := []
  for (f, p) in fns do
    let q ← fnOf' wide f p
    let q := if loud then dbgTrace p.head.name fun _ => q else q
    let d ← (allocate (tgt x86 q) q).mapError (s!"{p.head.name}: " ++ ·)
    gap := gap ++ [(f, (8 * max d.slots q.ps.length + 15) / 16 * 16)]
  let mut todo : Array (Nat × String × Array It × Array Nat × Option Fn) := #[]
  for k in [1, 2, 3] do todo := todo.push (k, s!"out{k}", ofPats x86 (stub T k) 0, #[], none)
  for (f, p) in fns do
    let q ← fnOf' gap f p
    let d ← (allocate (tgt x86 q) q).mapError (s!"{p.head.name}: " ++ ·)
    if q.gap < 8 * d.slots then throw s!"{p.head.name}: the gap is too small"
    todo := todo.push (f, p.head.name, d.code, d.hints, some q)
  -- room, stack and steps, callees first
  let mut info : Std.HashMap Nat Info := {}
  for k in [1, 2, 3] do info := info.insert k ⟨0, 40, 16, 128, false⟩
  for _ in [0:60] do
    for (f, _, code, _, q) in todo do
      if let some q := q then
        if !info.contains f && q.body.calls.all info.contains then
          let cs := q.body.calls.filterMap (info[·]?)
          info := info.insert f ⟨0, cs.foldl (fun m i => max m (q.frame + i.room)) (q.frame + 256),
            cs.foldl (fun m i => max m (i.deep + (if x86 then 8 else 16))) (if x86 then 0 else 16),
            2 ^ (64 * nest q.body + (2 * code.size + 4 * q.frame + 16 + (cs.map (·.cost + 5)).sum).log2 + 1), !hs.any fun (d, k) => key (hasher d k).head.name == f⟩
  let stack := (pace T * (stored T).length + over T + (E.map fun (f, _) => (info.getD f ⟨0, 0, 0, 0, false⟩).deep).foldl max 0 + 16640 + 15) / 16 * 16
  let mut entryInfos := []
  let mut keeps := []
  for (f, p) in E do
    let room := ((info.getD f ⟨0, 0, 0, 0, false⟩).room + 15) / 16 * 16
    let (w, w') := (room / 4096 * 4096, room % 4096)
    let (a, b) := entry T (onStack T p.head) w w' (burnt T stack)
    entryInfos := entryInfos ++ [(f, todo.size, w, w')]
    todo := todo.push (0, s!"wiping_{p.head.name}", ofPats x86 a 0 ++ #[.call f] ++ ofPats x86 b 1000, #[], none)
    let (a, b) := keeper T (onStack T p.head) w w' (burnt T stack)
    keeps := keeps ++ [(f, todo.size, w, w')]
    todo := todo.push (0, s!"prog_{p.head.name}", ofPats x86 a 0 ++ #[.call f] ++ ofPats x86 b 1000, #[], none)
  let mut addr : Std.HashMap Nat Nat := {}
  let mut at_ := #[]
  for (f, n, code, _) in todo do
    let bs ← (assemble x86 code pos fun _ => pos).mapError (s!"{n}: " ++ ·)
    if f != 0 then addr := addr.insert f pos
    at_ := at_.push pos
    pos := pos + pad (bs.foldl (· + ·.length) 0) T.span
  let first := parts.size
  let mut pieces := []
  let mut items := #[]
  let mut counts := #[]
  for ((f, n, code, hints, _), a) in todo.zip at_ do
    let bs ← assemble x86 code a fun g => addr.getD g 0
    let flat := bs.toList.flatten
    let size := pad flat.length T.span
    let count := (bs.filter (!·.isEmpty)).size
    if f != 0 then pieces := pieces ++ [(f, (⟨parts.size, count, number' hints.toList 16⟩ : Piece))]
    parts := parts.push (size, number' (flat ++ .replicate (size - flat.length) (if x86 then 0xCC else 0)) 8)
    names := names.push n; items := items.push (code, bs); counts := counts.push count
  let infos := todo.toList.filterMap fun (f, _) => (info[f]?).map fun i => (f, { i with at_ := addr.getD f 0 })
  pure (⟨⟨T, x86, parts.toList, stack, hs.map (fun (d, k) => let f := key (hasher d k).head.name; (f, addr.getD f 0, d, k)), infos, pieces,
    entryInfos.map (fun (f, j, w, w') => (f, ⟨first + j, counts[j]!, w, w'⟩)), tabs, gap⟩, src, names, items⟩,
    keeps.map fun (f, j, w, w') => (f, ⟨first + j, counts[j]!, w, w'⟩))

def checkK (B : Built) (keeps : List (Nat × EntryInfo)) (v : Proc → Option (Fn × (Dyn → Processor.K Unit))) (full : Bool) : IO Nat := do
  let D := B.D
  let mut bad := 0
  for (f, p) in B.S.E ++ B.S.L do
    unless (if full then D.fnOk v B.S f else (D.fn v B.S f).all (quick D f)) do
      IO.println s!"function {p.head.name} fails {(D.fn v B.S f).map (explain D f)}"; bad := bad + 1
  for (f, p) in B.S.H do
    unless (if full then D.hfnOk B.S f else (D.hfn B.S f).all (quick D f)) do IO.println s!"function {p.head.name} fails"; bad := bad + 1
  for (_, p) in B.S.E do
    unless D.endsOk v p do IO.println s!"entry {p.head.name} does not end with a commit (it is for empty stores)"
  unless full do return bad
  for k in [1, 2, 3] do unless D.stubOk k do IO.println s!"stub {k} fails"; bad := bad + 1
  for (_, p) in B.S.E do unless D.entryInfoOk p && D.keepOk keeps p do IO.println s!"entry {p.head.name} fails"; bad := bad + 1
  for (_, p) in B.S.E ++ B.S.L ++ B.S.H do for t in p.tables do unless D.tabOk t do IO.println s!"table {t.name} fails"; bad := bad + 1
  unless D.hooksOk B.S do IO.println "hooks fail"; bad := bad + 1
  pure bad
/-- DIR x64|a64 [full] [loud] -/
def mainK (U : List Proc) (vecs : Cfg → Proc → Option (Fn × (Dyn → Processor.K Unit))) (args : List String) : IO UInt32 := do
  let named (s : String) := (s.replace "prog_" "moulin_").replace "PROG_" "MOULIN_"
  let dir : System.FilePath := args.headD "."
  let x86 := args.getD 1 "x64" == "x64"
  let (B, keeps) ← IO.ofExcept (buildK x86 (args.contains "loud") vecs U)
  let B' : Built := { B with D := { B.D with entryInfos := keeps } }
  let ns := if x86 then "MoulinX64" else "MoulinA64"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "image.s") (named (asm B))
  IO.FS.writeBinFile (dir / "image.bin") ⟨((B.D.parts.flatMap bytesOf).map (·.toUInt8)).toArray⟩
  IO.FS.writeFile (dir / "image.spec") (spec B')
  IO.FS.writeFile (dir / "moulin.h") (((named (header B ⟨[], [], U⟩)).replace "An entry zeroes pub and sec when it ends: the store is what the last commit was given."
    "An entry leaves the store in pub and sec. A call runs whole and alone, the public part is read between calls only, and the store is never copied; after a call that was cut the store is wiped. Pointers given to callbacks hold until these return.\n   make, asm and hear get empty stores (hear: the file as msg and priv), starts get zero stores, later calls the same arrays unchanged, with priv and coins empty. Further rules: RULES.md.").replace " but tag, on a workspace and arrays of its own" "" |>.replace
    "returns 1 when the store is durable; on any other value the entry ends at once" "reads nothing and returns 1; it is no veto")
  IO.FS.writeFile (dir / "image.map") (← IO.ofExcept (map B (vecs (B.D.cfg fun _ => none))))
  IO.FS.writeFile (dir / s!"{ns}.lean") (leanBytes B' ns)
  let more := s!"def keeps : List (Nat × EntryInfo) := [{", ".intercalate (keeps.map fun (f, g) => s!"({f}, ⟨{g.part}, {g.count}, {g.w}, {g.w'}⟩)")}]\n\nend\nend"
  IO.FS.writeFile (dir / s!"{ns}Data.lean") ((leanData B ns s!"MoulinBinary.Bin.{ns}").replace "\nend\nend" more)
  IO.FS.writeFile (dir / s!"{ns}.json") ("{" ++ ", ".intercalate (B.D.pieces.map fun (f, u) => s!"\"{f}\": [\"{B.names[u.part]!}\", {u.count}]") ++ "}\n")
  IO.println s!"{(B.D.parts.map (·.1)).sum} bytes, {(B.D.pieces.map (·.2.count)).sum} operations, {B.D.pieces.length} functions, stack {B.D.stack}, steps 2^{(B.D.info.map (·.2.cost.log2)).foldl max 0}"
  let bad ← checkK B keeps (vecs (B.D.cfg fun _ => none)) (args.contains "full")
  IO.println s!"{bad} checks fail"
  return if bad > 0 then 1 else 0

end Small.Tool
