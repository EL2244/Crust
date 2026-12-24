import Isa.Include
/-! # The text that text.py writes, read line by line (part of the statements of Small/Reading)

A heading; then parts of code (labels, instructions, padding) and of data (alignments, labels, numbers).  An instruction is read by the parsers of Machine, and a name is
the number of an instruction, or of a block of data with a place in it. -/
namespace NistP.Small.Reading
open Isa Isa.Core Isa.X86

def begins (s : String) (l : Str) : Bool := s.toList.isPrefixOf l
def isName (l : Str) : Bool := l.all fun c => c.isAlphanum || c == '_'
def uncommented : Str → Str
  | '/' :: '/' :: _ | [] => []
  | c :: r => c :: uncommented r
def number : Str → Option Int
  | '-' :: r => (parseNat r).map (-Int.ofNat ·)
  | r => (parseNat r).map .ofNat
/-- Numbers of n bytes each: how many bytes, and their value, the first lowest -/
def bytes (n : Nat) (l : Str) : Option (Nat × Nat) := ((l.splitOn ',').mapM fun x => number (Str.trim x)).bind fun v =>
  if v.all fun x => -2 ^ (8 * n - 1) ≤ x && x < 2 ^ (8 * n) then some (n * v.length, v.foldr (fun x r => (x % 2 ^ (8 * n)).toNat + 2 ^ (8 * n) * r) 0) else none
def words : Nat → Nat → List W
  | 0, _ => []
  | n + 1, v => .ofNat 64 v :: words n (v / 2 ^ 64)

/-- Where the reading stands -/
structure Place where
  data : Bool := false
  falls : Bool := false      -- execution can arrive here
  tight : Bool := false      -- a call stands just before
  placed : Nat := 0      -- instructions
  closed : Nat := 0      -- blocks
  align : Nat := 1
  block : Option (Nat × Nat × Nat) := none      -- alignment, bytes and their value
  deriving DecidableEq, Inhabited

structure Read where
  code : List Instr := []
  labels : List (String × Nat) := []
  data : List Data := []
  names : List (String × Nat × Nat) := []
instance : Append Read := ⟨fun a b => ⟨a.code ++ b.code, a.labels ++ b.labels, a.data ++ b.data, a.names ++ b.names⟩⟩

namespace Place
variable (s : Place)
def put (i : Instr) : Place × Read :=
  ({ s with placed := s.placed + 1, falls := ![Mn.s .jmp, .s .ret, .s .ud, .a .b, .a .ret, .a .udf].contains i.mn, tight := i.mn == .s .call || i.mn == .a .bl }, { code := [i] })
/-- Running off the end of a part of code, or into a function, is a trap. -/
def trap : Place × Read := if s.falls then s.put { mn := .s .ud } else (s, {})
def close (align := 1) : Place × Read := match s.block with
  | some (a, n, v) => ({ s with block := none, closed := s.closed + 1, align }, { data := [⟨a, n, words ((n + 7) / 8) v⟩] })
  | none => ({ s with align }, {})
def opened : Nat × Nat × Nat := s.block.getD (s.align, 0, 0)
def add (x : Nat × Nat) : Place × Read := let (a, n, v) := s.opened; ({ s with block := some (a, n + x.1, v + 256 ^ n * x.2), align := 1 }, {})
end Place
def andThen (x : Place × Read) (f : Place → Place × Read) : Place × Read := ((f x.1).1, x.2 ++ (f x.1).2)

/-- One line.  The empty line ends the text.  Padding is of NOPs, not behind a call, or of traps that nothing runs into; in data it is of zeros, and continues a block that is aligned as well. -/
def line (raw : Str → P RawInstr) (look : String → P (Sym × Nat)) (s : Place) (l : Str) : Option (Place × Read) :=
  if begins "L" l then
    if l.getLast? != some ':' || !isName l.dropLast then none
    else if s.data then some ({ s with block := some s.opened }, { names := [(Str.str l.dropLast, s.closed, s.opened.2.1)] })
    else some ({ s with falls := true }, { labels := [(Str.str l.dropLast, s.placed)] })
  else if begins "  ." l && !begins "  .inst " l then
    if l == "  .arch_extension sve".toList || l == "  .arch_extension sve2".toList then some (s, {})
    else if begins "  .p2align " l then match (l.drop 11).splitOn ',', s.data with
      | [k], false => if k.all Char.isDigit && !s.tight then some (s, {}) else none
      | [k, x], false => if k.all Char.isDigit && x == " 0xcc".toList && !s.falls then some (s, {}) else none
      | [k, x], true => (parseNat k).bind fun k => if x != " 0x0".toList then none else some <|
          if s.block.isSome && s.opened.1 % 2 ^ k == 0 then s.add ((2 ^ k - s.opened.2.1 % 2 ^ k) % 2 ^ k, 0) else s.close (max s.align (2 ^ k))
      | _, _ => none
    else if begins "  .skip " l then match (l.drop 8).splitOn ',' with
      | [k, x] => if k.all Char.isDigit && x == "204".toList && !s.data && !s.falls then some (s, {}) else none
      | _ => none
    else if s.data then ([("  .quad ", 8), ("  .long ", 4), ("  .byte ", 1)].find? (begins ·.1 l)).bind fun d => (bytes d.2 (l.drop 8)).map s.add
    else none
  else if begins "FASTP_" l || l.isEmpty then
    if l.isEmpty || begins "FASTP_TEXT " l && isName (l.drop 11) then some (andThen (andThen s.close (·.trap)) fun s => ({ s with data := false }, {}))
    else if begins "FASTP_RODATA " l && isName (l.drop 13) then some (andThen s.close fun s => ({ s with data := true }, {}))
    else if begins "FASTP_END " l && isName (l.drop 10) then some (s, {})
    else if begins "FASTP_LOCAL " l && isName (l.drop 12) && !s.data then      -- a function begins with its name and endbr64
      some (andThen (andThen s.trap fun s => (s, { labels := [(Str.str (l.drop 12), s.placed)] })) (·.put { mn := .s .nop }))
    else none
  else if s.data then none
  else if l == "  rep stosq".toList then some (s.put { mn := .s .repStosq, ops := [.label (.code s.placed)] })      -- stores a word and runs again
  else (raw (uncommented l) >>= (·.resolve look)).toOption.map s.put

def lines (raw : Str → P RawInstr) (look : String → P (Sym × Nat)) : Place → List Str → Option (Place × Read)
  | s, [] => some (s, {})
  | s, l :: r => (line raw look s l).bind fun x => (lines raw look x.1 r).map fun y => (y.1, x.2 ++ y.2)

def symbols (labels : List (String × Nat)) (names : List (String × Nat × Nat)) : List (String × Sym × Nat) :=
  labels.map (fun e => (e.1, .code e.2, 0)) ++ names.map fun e => (e.1, .data e.2.1, e.2.2)
def look (t : List (String × Sym × Nat)) (n : String) : P (Sym × Nat) := match t.lookup n with | some x => pure x | none => throw n

/-- From place s on, the text holds r and ends with the empty line; the names of t are distinct. -/
def Reads (raw : Str → P RawInstr) (t : List (String × Sym × Nat)) (s : Place) (text : List String) (r : Read) : Prop :=
  text.getLast? = some "" ∧ (t.map (·.1)).Nodup ∧ (lines raw (look t) s (text.map String.toList)).map (·.2) = some r

/-- The lines hold this program, after the heading. -/
def Holds (raw : Str → P RawInstr) (heading text : List String) (p : Program) : Prop :=
  text.take heading.length = heading ∧ ∃ names, Reads raw (symbols p.labels names) {} (text.drop heading.length) ⟨p.code, p.labels, p.data, names⟩

/-- `text_lines x "file"` defines x, the lines of the file. -/
elab "text_lines " n:ident f:str : command => do
  let l := (← Isa.readSource f.getString).splitOn "\n"
  Lean.Elab.Command.liftCoreM do
    let x := (← Lean.getCurrNamespace) ++ n.getId
    discard <| addList x l

end NistP.Small.Reading
