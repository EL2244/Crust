import Fastp.Funs
import NistP.Small.Api
/-! # Words and bytes of the translation, as the specification reads them (part of the statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std fastp
open Isa (W)

def wl (l : List U64) : List W := l.map (·.bv)
def nl (l : List U64) : List ℕ := l.map (·.val)
def bl (l : List U8) : Bytes := l.map fun x => .ofBitVec x.bv
/-- The number in words, lowest first. -/
def num (l : List U64) : ℕ := number (wl l)
/-- The number in slot i. -/
def slotOf (m : machine.Memory) (i : ℕ) : ℕ := number (words (wl m.val) (number9 (slot i)))
/-- n bytes, eight in a word, the first lowest. -/
def packed (b : List U8) (n : ℕ) : List W :=
  (List.range (cellsOf n)).map fun k => .ofNat 64 ((((b.take n).drop (8 * k)).take 8).foldr (fun x w => x.val + 256 * w) 0)

end NistP.Small.Aeneas
