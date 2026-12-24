import Refine.GlazeProof.Statement.Base
/-! # Bits, and bytes as elements of F_2[x]/(x^8 + x^4 + x^3 + x + 1) -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Finset
open Common (Bytes)
open Glaze (Flow)

/-- Bit j is bit j mod 8 of byte j / 8. -/
abbrev Bits := ℕ → ZMod 2
def bit (x e : ℕ) : ZMod 2 := if x.testBit e then 1 else 0
def flowBits (f : Flow) : Bits := fun j => bit (f (j / 8)) (j % 8)
def bitsOf (b : Bytes) : Bits := flowBits (b.getD · 0)
def bytesOf (n : ℕ) (x : Bits) : Bytes := (List.range n).map fun i => .ofNat 256 (∑ e ∈ range 8, 2 ^ e * (x (8 * i + e)).val)
/-- Each byte times x. -/
def timesX (s : Bits) : Bits := fun j => (if j % 8 = 0 then 0 else s (j - 1)) + if j % 8 ∈ [0, 1, 3, 4] then s (8 * (j / 8) + 7) else 0
/-- Each byte of s times the byte with the bits t. -/
def times (t : Bits) (s : Bits) : Bits := ∑ e ∈ range 8, t e • timesX^[e] s

end Refine.GlazeLasting.Setup
