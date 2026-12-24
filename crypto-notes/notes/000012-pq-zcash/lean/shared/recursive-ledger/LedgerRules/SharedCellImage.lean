import LedgerRules.EightWordTest
/-! Both cells read off one image (union; sections 6, 7 = V in the eight-word form, 17, 18 = S). -/
namespace CompiledCircuits
namespace SharedImage
def u8 (b : ByteArray) (o lim : Nat) : UInt64 := if o < lim then (b.get! o).toUInt64 else 0
def w64 (b : ByteArray) (lim o : Nat) : TowerField.K := (u8 b o lim ||| u8 b (o + 1) lim <<< 8 ||| u8 b (o + 2) lim <<< 16 ||| u8 b (o + 3) lim <<< 24 ||| u8 b (o + 4) lim <<< 32 ||| u8 b (o + 5) lim <<< 40 ||| u8 b (o + 6) lim <<< 48 ||| u8 b (o + 7) lim <<< 56).toBitVec
variable (m : ByteArray)
def hw (i : Nat) : Nat := (w64 m m.size (8 * i)).toNat
def sec (i : Nat) : ByteArray := let o := 1024 + ((List.range i).map fun j => (hw m (24 + j) + 63) / 64 * 64).sum; m.extract o (o + hw m (24 + i))
end SharedImage
open SharedImage
/-- Untrusted: op lists and layouts of V (g: its child's verifier; μ, e: the cut form) and of S -/
structure AdC where
  (p p' : Prog)
  (L L' : Lay)
  (g e : Prog × Lay)
  gs : List (Prog × Lay)
  (a a' : Adv)
  μ : HiddenVerifierText.Map
namespace Cfg
variable (c : Cfg) (m : ByteArray) (d : AdC)
/-- net, branch (also in both circuit ids), ids, eight public words on lane V, four on S; a seal holds a full table -/
def headQ : Bool := [8, 9, 23, 87, 56, 120].map (hw m) = [c.net, c.branch, 8, 10, 2, 1] && c.lgE < hw m 14
/-- The cell and child test of an image; c is its parameter, d is advice -/
def cellsQ : Bool := c.headQ m && c.check .s (sec m 17) (sec m 18) d.p' d.L' d.gs d.a' && c.checkCWide (sec m 6) (sec m 7) d.p d.L d.g d.a d.μ d.e
end Cfg
end CompiledCircuits
