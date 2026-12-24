import NistP.GoSmall.Words.BitsCode
import NistP.GoSmall.Words.BitsShapes
import NistP.GoSmall.Words.Kernel
import NistP.GoSmall.Check.Bits
/-! # Bytes, digests and digits: the functions and their checks -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Bits
open Isa NistP.Edge NistP.Edge.Sym NistP.GoSmall.Bits

/-- A function that writes its first argument and reads the second: objects of `n` elements of `e` bytes, and of `k` of `d` bytes. -/
def into (f : String) (e n d k : Nat) : Sum := ⟨f, [.arr 0 false true, .arr 1 true false], [⟨e, e * n, true⟩, ⟨d, d * k, false⟩], false, false, 0, none⟩
/-- One that reads nine words and writes `n` bytes. -/
def filling (f : String) (n : Nat) : Sum := ⟨f, [.arr 0 true false, .arr 1 false true], [⟨8, 72, false⟩, ⟨1, n, true⟩], false, false, 0, none⟩

/-- The shapes whose digits are asked for with the tag bit. -/
def secret (name : String) : Bool := name.startsWith "secret"

/-- Job number i. -/
def found (i : Nat) (u : Sum) (n : Nat) (want : Nat → Nat → Form) : Bool :=
  jobs[i]?.any fun j => { j.sum with id := 0 } == u && j.sum.fault.isNone && (fnAt code j.sum.id).any (gives · n want)

def leftmostOk (b n : Nat) : Bool := found ((if b = 384 then code.leftmost384_1.id else code.leftmost521_1.id) + n)
  (into s!"leftmost{b}_{n + 1}" 8 9 1 (n + 1)) 9 fun j i => ofBytes (n + 1) (8 * (n + 1) - b + (64 * j + i))

def_value firsts : List (String × Nat) := shapes.map fun s => (s.1, jobs.findIdx (·.sum.name == s!"digits_{s.1}_0"))
def digitsOk (s : String × GoSmall.Shape) : Bool := (List.range s.2.count).all fun m => decide (s.2.first (m + 1) - s.2.first m ≤ 15) &&
  found ((firsts.lookup s.1).getD 0 + m) (into s!"digits_{s.1}_{m}" 2 s.2.columns 8 9) s.2.columns (marked s.2 (secret s.1) m)

copies leftmostOk digitsOk

end NistP.GoSmall.Words.Bits
