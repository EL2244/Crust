import Isa.Text
import Isa.Source
/-! # The text that dump.py writes, read line by line (part of the statements of Asm/Text.lean)

Three lines of heading, and on arm64 a fourth for the vector length; labels and instructions; blocks of data, each with three lines of heading, of which the last is its label.  An instruction is
read by the parsers of Machine, and a name is the number of an instruction or of a block. -/
namespace NistP.GoSmall.Asm.Dump
open Isa Isa.Core Isa.X86

def isData (l : Str) : Bool := l.take 13 == "FASTP_RODATA ".toList

def isComment (l : Str) : Bool := l.take 2 == ['/', '*'] && (l.drop 2).dropWhile (· != '*') == ['*', '/']
def isLabel (l : Str) : Bool := l.take 4 == "Lgo_".toList && l.getLast? == some ':' && l.dropLast.all fun c => c.isAlphanum || c == '_'

def labels : List Str → Nat → List (String × Nat)
  | [], _ => []
  | l :: r, i => if isLabel l then (Str.str l.dropLast, i) :: labels r i else labels r (i + 1)

/-- The blocks, from the last line back, with the words that wait for their heading. -/
def blocks : List Str → List W → List (String × Data) → Option (List (String × Data))
  | [], [], done => some done
  | name :: align :: head :: r, ws, done =>
    if isData head then
      if align == "  .p2align 3, 0x0".toList && isLabel name && name == 'L' :: head.drop 13 ++ [':'] then blocks r [] ((Str.str name.dropLast, ⟨8, 8 * ws.length, ws⟩) :: done) else none
    else if name.take 8 == "  .quad ".toList then (parseNat (name.drop 8)).bind fun v => blocks (align :: head :: r) (.ofNat 64 v :: ws) done
    else none
  | _, _, _ => none

def look (code : List (String × Nat)) (data : List String) (n : String) : P (Sym × Nat) :=
  match code.lookup n, data.idxOf? n with
  | some i, none => pure (.code i, 0)
  | none, some j => pure (.data j, 0)
  | _, _ => throw n

def instr (raw : Str → P RawInstr) (code : List (String × Nat)) (data : List String) (l : Str) : Option Instr :=
  (raw l >>= (·.resolve (look code data))).toOption

/-- The lines of a file; the last is what follows the last line break. -/
elab "include_lines " f:str : term => return Lean.toExpr ((← Isa.readSource f.getString).splitOn "\n")

/-- The lines hold this program. -/
def Holds (raw : Str → P RawInstr) (header : String) (more : List String) (text : List String) (p : Program) : Prop :=
  let lines : List Str := (text.drop (3 + more.length)).dropLast.map String.toList
  let code := lines.takeWhile (!isData ·)
  text[0]? = some s!"#include \"{header}\"" ∧ (text[1]?.any (isComment ·.toList) ∧ text[2]? = some "FASTP_TEXT go_small" ∧ (text.drop 3).take more.length = more) ∧ text.getLast? = some "" ∧
  ∃ data, blocks (lines.dropWhile (!isData ·)).reverse [] [] = some data ∧ p.data = data.map (·.2) ∧ p.labels = labels code 0 ∧ (p.labels.map (·.1) ++ data.map (·.1)).Nodup ∧
    (code.filter (!isLabel ·)).map (instr raw p.labels (data.map (·.1))) = p.code.map some

end NistP.GoSmall.Asm.Dump
