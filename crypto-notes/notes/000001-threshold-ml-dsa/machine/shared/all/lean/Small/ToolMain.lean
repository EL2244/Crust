import Small.ToolList
/-! Tool: files and self-check. No theorem uses it. -/
namespace Small.Tool
open Threshold Threshold.Processor
open Lang Ir

def hex2 (b : Nat) : String := String.ofList [Nat.digitChar (b / 16), Nat.digitChar (b % 16)]
partial def bytesOf (p : Nat × Nat) : List Nat :=
  if p.1 ≤ 64 then X.le p.1 p.2 else
    let h := p.1 / 2
    bytesOf (h, p.2 &&& (1 <<< (8 * h) - 1)) ++ bytesOf (p.1 - h, p.2 >>> (8 * h))
def hexOf (l : List Nat) : String := "0x" ++ (if l.isEmpty then "0" else String.join (l.reverse.map hex2))
def digitsOf (n : Nat) : Array Nat := if n == 0 then #[] else (bytesOf (n.log2 / 8 + 1, n)).toArray
def asm (B : Built) : String := Id.run do
  let mut s := "/* The image: these bytes and nothing else. */\n\t.text\n\t.balign 64\n\t.globl prog_image\nprog_image:\n"
  for (p, n) in B.D.parts.zip B.names.toList do
    if n.startsWith "prog_" then s := s ++ s!"\t.globl {n}\n\t.type {n}, %function\n{n}:\n" else s := s ++ s!"m_{n}:\n"
    let bs := (bytesOf p).toArray
    for r in [0:(bs.size + 31) / 32] do
      s := s ++ "\t.byte " ++ ",".intercalate ((bs.extract (32 * r) (32 * r + 32)).toList.map toString) ++ "\n"
  pure (s ++ "\t.section .note.GNU-stack,\"\",%progbits\n\t.section .note.gnu.property,\"a\"\n\t.balign 8\n\t.long 4, 16, 5\n\t.asciz \"GNU\"\n" ++
    s!"\t.long {if B.D.both then "0xc0000002" else "0xc0000000"}, 4, 1, 0\n")
def header (B : Built) (P : Program) : String :=
  let work := (B.D.entryInfos.map fun g => g.2.w + g.2.w').foldl max 0
  let old := C.header P
  let arch := if B.D.both then "__x86_64__" else "__aarch64__"
  let guard := s!"#if !defined(__ELF__) || !defined(__LP64__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__ || defined(__arm64e__) || !defined({arch})\n#error \"The image is for another target.\"\n#endif\n"
  let a := ((old.splitOn "/* Only for programs").head!.replace "#include <stdint.h>\n" ("#include <stdint.h>\n" ++ guard)).replace
    "on 0 the entry ends at once */" "on any other value the entry ends at once */"
  let a := (a.replace "/* Filled by the caller." "#ifndef PROG_IO\n#define PROG_IO\n/* Filled by the caller.").replace "} prog_io;\n" "} prog_io;\n#endif\n"
  let a := a.replace "and call no entry. */" "and call no entry but tag, on a workspace and arrays of its own. */"
  a ++ s!"/* Frames of the code. Owned by the caller, any content, for one call at a time. */\ntypedef union prog_work \{ uint64_t align_; uint8_t bytes[{work}]; } prog_work;\n" ++
    s!"#define PROG_WORK_BYTES sizeof(prog_work)\n/* The stack that a call uses and wipes. Callbacks and signal frames must fit into it, or wipe what they use below it. */\n#define PROG_STACK_BYTES {B.D.stack}\n\n" ++
    String.join (P.entries.map fun p => s!"void prog_{p.head.name}({C.params p true});\n") ++ "#endif\n"
def dom : Dom → String | .shake256 => ".shake256" | .shake128 => ".shake128" | .cshake => ".cshake"
def entriesOf (B : Built) : List (String × Nat × Nat) := B.S.E.filterMap fun (f, p) =>
  (B.D.entryInfos.lookup f).map fun g => (p.head.name, B.D.off g.part, g.w + g.w')
/-- The Lean text: bytes (trusted) and data. -/
def leanBytes (B : Built) (ns : String) : String :=
  s!"import Processor.Events\n/-! The bytes of the image. -/\nnamespace Threshold.Processor.{ns}\n\n" ++
  String.join (B.D.parts.zipIdx.map fun (p, j) => s!"/-- {B.names[j]!} -/\ndef p{j} : Nat := {hexOf (bytesOf p)}\n") ++
  s!"def parts : List (Nat × Nat) := [{", ".intercalate (B.D.parts.zipIdx.map fun (p, j) => s!"({p.1}, p{j})")}]\n" ++
  s!"def stack : Nat := {B.D.stack}\n" ++
  s!"def hooks : List (Nat × Nat × Dom × Nat) := [{", ".intercalate (B.D.hooks.map fun (f, a, d, k) => s!"({f}, {a}, {dom d}, {k})")}]\n" ++
  s!"def entries : List (String × Nat × Nat) := [{", ".intercalate ((entriesOf B).map fun (n, a, w) => s!"(\"{n}\", {a}, {w})")}]\n" ++
  s!"\nend Threshold.Processor.{ns}\n"
def spec (B : Built) : String :=
  s!"stack {B.D.stack}\n" ++ (if B.S.E.all (fun e => (e.2.head.arr 5).size.isSome) then "fixed 128\n" else "") ++
  String.join ((entriesOf B).map fun (n, a, w) => s!"entry {n} {a} {w}\n") ++
  String.join (B.D.hooks.map fun (_, a, d, k) => s!"hook {a} {(dom d).drop 1} {k}\n")
def leanData (B : Built) (ns bytes : String) : String :=
  let l {α : Type} (xs : List α) (f : α → String) := "[" ++ ",\n    ".intercalate (xs.map f) ++ "]"
  let D := B.D
  let (m, t) := if D.both then ("X64Fast", "X64.fast") else ("A64Fast", "A64.fast")
  s!"import Small.TopDef\nimport Small.{m}\nimport {bytes}\n/-! Hints and tables for the check of the binary. -/\nnamespace Threshold.Processor.{ns}\nopen Small\nnoncomputable section\n\n" ++
  String.join (D.pieces.map fun (_, u) => s!"def h{u.part} : Nat := {hexOf (digitsOf u.hints).toList}\n") ++
  s!"def info : List (Nat × Info) := {l D.info fun (f, i) => s!"({f}, ⟨{i.at_}, {i.room}, {i.deep}, Nat.pow 2 {i.cost.log2}, {i.res}⟩)"}\n" ++
  s!"def pieces : List (Nat × Piece) := {l D.pieces fun (f, u) => s!"({f}, ⟨{u.part}, {u.count}, h{u.part}⟩)"}\n" ++
  s!"def entryInfos' : List (Nat × EntryInfo) := {l D.entryInfos fun (f, g) => s!"({f}, ⟨{g.part}, {g.count}, {g.w}, {g.w'}⟩)"}\n" ++
  s!"def tabsAt : List (Nat × Nat) := {l D.tabs fun (f, k) => s!"({f}, {k})"}\ndef gaps : List (Nat × Nat) := {l D.gap fun (f, k) => s!"({f}, {k})"}\n" ++
  s!"def data : Data := ⟨{t}, {D.both}, parts, stack, hooks, info, pieces, entryInfos', tabsAt, gaps⟩\n\nend\nend Threshold.Processor.{ns}\n"

/-- walk, with a line for each node that fails. -/
partial def dwalk (F : Fr) (tbl : Nat → Option Info) (me : Info) (c : Code) (p : Pos) : Step :=
  let say (n : String) (r : Step) : Step := if r.isSome then r else
    dbgTrace s!"{n} fails at {p.pc}, hint {p.H % 65536}, next {((p.L.take 6).map fun m => (repr m.1).pretty 1000)}" fun _ => none
  match c with
  | .skip => some (p, .nil, 0)
  | .seq a b => do
    let (p, f, c) ← dwalk F tbl me a p
    let (p, g, d) ← dwalk F tbl me b p
    pure (p, f.seq g, c + d)
  | .ite c a b x y => say s!"ite {repr a} {repr b}" (p.live F (iteStep F c a b (dwalk F tbl me x) (dwalk F tbl me y)))
  | .loop i hi _ body => say s!"loop {i}" (p.live F (loopStep F i hi (dwalk F tbl me body)))
  | c => say ((repr c).pretty 1000) (walk F tbl me c p)
def explain (D : Data) (f : Nat) (q : Fn) : String := (Option.getD · "no data") (do
  let i ← D.tbl f
  let u ← D.pieces.lookup f
  let (n, v) ← D.parts[u.part]?
  let E : Num := q.ps.zipIdx.foldl (fun E (x, j) => ⟨fset E.A x E.n, fset E.B (96 + j) E.n, E.n + 4⟩) ⟨0, 0, 4⟩
  let L := decodes D.T u.count n v
  let k := if D.both then 0 else 1
  let r := dwalk ⟨D.T, q.gap, q.frame, maskOf D.T⟩ D.tbl i q.body ⟨some E, i.at_ + 4 * k, L.drop k, u.hints⟩
  pure s!"decoded {L.length} of {u.count}, ranked {ranked D.tbl i q}, body {r.isSome}")
/-- The check of a function without the facts on the layout. -/
def quick (D : Data) (f : Nat) (q : Fn) : Bool := (do
  let i ← D.tbl f
  let u ← D.pieces.lookup f
  let (n, v) ← D.parts[u.part]?
  guard (ranked D.tbl i q)
  walkFn D.tbl i D.T q u.count n v u.hints).isSome

end Small.Tool
