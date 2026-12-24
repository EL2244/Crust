import NistP.Edge.ReadC
import NistP.Edge.Switches
import NistP.Edge.Print
open NistP.Edge

def hexBytes (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: r => UInt8.ofNat (((C.number ("0x" ++ String.ofList [a, b])).map (·.1)).getD 0) :: go r
    | _ => []
  go s.toList
def hexOf (l : List Cell) : String := String.join (l.map fun
  | .byte b => let d := Nat.toDigits 16 b.toNat; String.ofList (if d.length < 2 then '0' :: d else d)
  | .unset => "??" | .part (.fn f) 0 => s!"<{f}>" | .part v 0 => s!"<{v.text}>" | _ => "")

/-- memcmp; CPUID and XGETBV from a list of answers. -/
def outside (cpu : List (List Nat × Nat)) : Outside := fun f args m =>
  match f, args with
  | "memcmp", [.ptr p, .ptr q, .int n] =>
    if m.ok p n 1 && m.ok q n 1 then do
      let (a, b) := (← number (m.read p n).reverse, ← number (m.read q n).reverse)
      pure (.int (if a < b then 2 ^ 32 - 1 else if a = b then 0 else 1), m)
    else none
  | "__edge_cpuid", [.int a, .int b, .int c] => some (.int ((cpu.lookup [a, b % (2 ^ 32 - 1), c]).getD 0), m)
  | "xgetbv", [.int a, .int b] => some (.int ((cpu.lookup [a, b]).getD 0), m)
  | "__edge_constant_p", [_] => some (.int 0, m)
  | _, _ => none

/-- One call.  Arguments: a number; b:HEX a buffer that holds these bytes; o:N one of N bytes without values; @K+N the place N bytes
into the buffer of argument K; p:K+N,.. an array of such places; cpu:A.B.C=V an answer of CPUID (or A.B=V of XGETBV), which is no argument. -/
def call (P : Program) (words : List String) : String := Id.run do
  let f :: ws := words | return ""
  let num (s : String) := ((C.number s).map (·.1)).getD 0
  let mut m : Mem := (P.data.map fun d => ⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩).toArray
  let mut args : Array Val := #[]
  let mut cpu := []
  let mut mine := #[]
  for w in ws do
    let place (s : String) : Val := match s.splitOn "+" with
      | [k, n] => match args[num k]! with | .ptr p => .ptr { p with off := num n } | v => v
      | _ => .int 0
    let cells : Option (List Cell) :=
      if w.startsWith "b:" then some ((hexBytes (w.drop 2).toString).map .byte)
      else if w.startsWith "o:" then some (.replicate (num (w.drop 2).toString) .unset)
      else if w.startsWith "p:" then some (((w.drop 2).toString.splitOn ",").flatMap fun s => (encode 8 (place s)).getD [])
      else none
    if let some c := cells then
      args := args.push (.ptr ⟨m.size, 0, c.length, 0⟩)
      mine := mine.push m.size
      m := m.push ⟨c.toArray, true, 1, some (2 ^ 32 * m.size)⟩
    else if w.startsWith "@" then args := args.push (place (w.drop 1).toString)
    else if w.startsWith "cpu:" then
      let [k, v] := (w.drop 4).toString.splitOn "=" | return "bad answer"
      cpu := ((k.splitOn ".").map num, num v) :: cpu
    else args := args.push (.int (num w))
  let hidden := (ws.filter (·.startsWith "hide:")).map fun w => num (w.drop 5).toString
  let shown := (args.toList.zipIdx.filter fun a => !hidden.contains a.2).map (·.1)
  match run P (outside cpu) 1000000 f (shown.take (shown.length - hidden.length)) ⟨#[], m, []⟩ with
  | some (.ok v, s) =>
    return s!"{v.text} {" ".intercalate (mine.toList.map fun b => hexOf s.mem[b]!.cells.toList)} # {s.seen.length} {hash (reprStr (s.seen.take 1000))}"
  | _ => return "stuck"

/-- edgex print|exact|tokens|types|run "SWITCHES" FILE..; run reads calls from the standard input (hide:K after the arguments: buffer K is not passed).
The first UNITS files (a variable of the environment; else 1) are the translation units. -/
def main (args : List String) : IO UInt32 := do
  let how :: sw :: paths := args | IO.eprintln "edgex print|exact|tokens|types|run SWITCHES FILE.."; return 2
  let files ← paths.mapM fun (p : String) => do pure (C.fileName p, ← IO.FS.readFile p)
  if how == "tokens" then
    match files.mapM C.lexed >>= C.tokens (C.switches sw) with
    | .ok t => IO.println ("\n".intercalate (t.toList.map (·.text))); return 0
    | .error e => IO.eprintln e; return 1
  match C.reading (C.switches sw) files (((← IO.getEnv "UNITS").bind (·.toNat?)).getD 1) with
  | .error e => IO.eprintln e; return 1
  | .ok r =>
    if how == "print" then IO.print (r.prog.readable r.vars r.data)
    if how == "exact" then IO.print r.prog.exact
    if how == "types" then
      let kind (t : C.CT) := match t.bare with | .int b .. => s!"int{b}" | .ptr _ => "ptr" | .struct _ => "struct" | _ => "void"
      for t in r.types do if let .func a ps := t.2 then IO.println (" ".intercalate (t.1 :: (a :: ps.list).map kind))
    if how == "run" then
      let input ← IO.getStdin
      repeat
        let l ← input.getLine
        if l.isEmpty then break
        IO.println (call r.prog ((l.trimAscii.toString.splitOn " ").filter (· != "")))
    return 0
