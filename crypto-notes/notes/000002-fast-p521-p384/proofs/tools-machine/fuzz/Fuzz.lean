import Lean.Data.Json
import Isa.X86.CrossCheck
import Isa.Sem
/-! The Lean side of the fuzzer of the assembly parser (a test; see fuzz.py). -/
open Isa.Core Isa.X86

/-- For each text (one JSON string a line): 0 and the reason if the parser refuses it, 1 if it takes it, 2 if also every
instruction has a meaning. -/
def accept (file : String) : IO Unit := do
  let out ← IO.getStdout
  for l in ← IO.FS.lines file do
    match Lean.Json.parse l >>= (·.getStr?) with
    | .error e => out.putStrLn s!"0 json {e}"
    | .ok t =>
      match parseFiles [(true, t)] with
      | .error e => out.putStrLn s!"0 {((e.splitOn ": ").getD 1 "").take 40 |>.toString.replace "\n" " "}"
      | .ok r => out.putStrLn (if r.prog.code.all fun i => i.mn == .s .ud || (sem i).isSome then "2" else "1")

def look (n : String) : P (Sym × Nat) := pure (if n == "D" then .data 0 else .code 0, 0)

def means (l : String) : Bool :=
  match parseRaw true l.toList >>= (·.resolve look) with
  | .ok i => (sem i).isSome
  | .error _ => false

/-- Every mnemonic of the parser with every list of up to three of the operands (vector instructions: four), as far as it has a meaning. -/
def enum (part parts : Nat) : IO Unit := do
  let out ← IO.getStdout
  let gpr := ["%rax", "%rcx", "%r9", "%eax", "%ecx", "%r9d", "%ax", "%cx", "%r9w", "%al", "%cl", "%ah", "%r9b"]
  let imm := ["$1", "$0", "$200", "$-1", "$0x8000", "$0x80000000", "$0x123456789"]
  let mem := ["(%rsi)", "8(%rsi,%rdx,4)", "D(%rip)", "T(%rip)"]
  let vec := ["%xmm1", "%xmm9", "%xmm17", "%ymm1", "%ymm9", "%ymm17", "%zmm1", "%zmm9", "%k1", "%k0"]
  let bc := ["(%rsi){1to2}", "(%rsi){1to4}", "(%rsi){1to8}", "(%rsi){1to16}"]
  let scal := (scalarTable.toList.map (·.1) ++ ["cltq", "cdqe", "movq", "movd"] ++
    ["movz", "movs"].flatMap fun m => ["b", "w", "l", "q"].map (m ++ ·)).flatMap fun m => ["", "b", "w", "l", "q"].map (m ++ ·)
  let cmps := ["eq", "lt", "le", "neq", "nlt", "nle"].flatMap fun c => ["", "u"].flatMap fun u => ["b", "w", "d", "q"].map (s!"vpcmp{c}{u}" ++ ·)
  let vecs := (vectorTable.toList.map (·.1) ++ cmps).eraseDups
  let jobs := (scal.eraseDups.map (·, true) ++ vecs.map (·, false)).mergeSort (fun a b => a.1 ≤ b.1)
  for ((m, scalar), k) in jobs.zipIdx do
    if k % parts != part then continue
    let all := if scalar then gpr ++ imm ++ mem ++ ["T", "*%rax", "%xmm1", "%k1"] else vec ++ mem.take 3 ++ bc ++ ["%rax", "%eax", "%ax", "%al", "$1", "$200"]
    let last := if scalar then all else all ++ (vec ++ ["(%rsi)"]).flatMap fun x => [x ++ "{%k3}", x ++ "{%k3}{z}", x ++ "{z}"]
    let try_ (ops : List String) : IO Unit := do
      let l := m ++ " " ++ ", ".intercalate ops
      if means l then out.putStrLn l
    try_ []
    for a in last do
      try_ [a]
      for b in all do
        try_ [b, a]
        for c in all do
          try_ [c, b, a]
          if !scalar then
            for d in ["$1", "$200", "%xmm3", "%ymm3", "%zmm3", "%rax", "(%rsi)"] do try_ [d, c, b, a]

/-- For each pair of instructions (a JSON list of two strings a line): 1 if they are spelled differently and the model gives
both the same meaning.  (Where the spelling is the same, the difference lies in the address of a symbol.)  Two spellings
that CrossCheck does not know: objdump has names for immediates of pclmulqdq (and gives 2 and 3 those of 16 and 17), and LLVM exchanges the sources of vpmaxsw. -/
def same (file : String) : IO Unit := do
  let read (l : String) := (parseRaw true l.toList >>= (·.resolve fun n => pure (.code (hash n).toNat, 0))).toOption
  let meaning (l : String) := (read l).bind sem |>.map (toString <| repr ·)
  let form (l : String) := (read l).map (CrossCheck.normal fun _ => 0)
  let named (l : String) := [("lqlq", 0), ("hqlq", 1), ("lqhq", 16), ("hqhq", 17), ("lqhq", 2), ("hqhq", 3)].filterMap fun (n, i) =>
    match l.splitOn s!"pclmul{n}dq " with | [v, r] => some s!"{v}pclmulqdq ${i},{r}" | _ => none
  let exchanged (i : Instr) : Instr := match i.mn, i.ops with | .v .vpmaxsw, [d, x, y] => { i with ops := [d, y, x] } | _, _ => i
  for l in ← IO.FS.lines file do
    match Lean.Json.parse l >>= Lean.fromJson? (α := List String) with
    | .ok [a, b] =>
      let equal := (named b).any (meaning a == meaning ·) || form a != form b && (meaning a == meaning b || (form a).map exchanged == form b)
      IO.println (if (meaning a).isSome && equal then "1" else "0")
    | _ => IO.println "0"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["same", f] => same f; pure 0
  | ["places", f] => let r ← readFiles [f]; IO.println (Lean.toJson (r.lines.map (·.2), r.prog.labels)).compress; pure 0
  | ["alike", f] =>      -- whether the parser reads two texts as one program
    let texts ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile f) >>= Lean.fromJson? (α := List String))
    let [.ok a, .ok b] := texts.map fun t => parseFiles [(true, t)] | IO.println false; pure 0
    IO.println (a.prog.code == b.prog.code && a.prog.labels == b.prog.labels && a.prog.data == b.prog.data); pure 0
  | ["accept", f] => accept f; pure 0
  | ["enum", i, n] => enum i.toNat! n.toNat!; pure 0
  | "check" :: cc :: f :: flags =>
    let (n, b, es) ← CrossCheck.check cc flags.toArray [f] false
    IO.println s!"COMPARED {n} {b}"
    for e in es do IO.println s!"DIFF {e}"
    pure 0
  | _ => IO.eprintln "fuzzx accept|same|places|alike FILE | enum I N | check CC FILE FLAGS.."; pure 2
