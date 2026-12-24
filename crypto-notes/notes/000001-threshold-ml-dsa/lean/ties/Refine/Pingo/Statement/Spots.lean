import Refine.Pingo.Statement.Apart
/-! # What a cell reads at its spot

ReadsTape says that a cell of the table reads no bit outside its spot, which a cell that reads fewer bits meets too. Here each cell is written
on the bits of its spot. Bits and gates are these bits, and a piece is these bits and then zeros up to 256. An element of the field is the first
255 of its 256 bits modulo the prime, and each value of a mask is 80 bits modulo q. No claim here puts uniform bits in the place of the streams,
and none gives the law of a cell. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn)
variable {Γ : Family}

/-- The cells under a pair key. -/
def onPair : Cell Γ → Bool | .elem (.pad ..) | .gate .. | .mask _ => true | _ => false
/-- v is the reading of the n bits of g from place i. -/
def OnSpot (g : Masks.Stream) (i n : ℕ) : (c : Cell Γ) → c.Ans → Prop
  | .bit .., v => n = 1 ∧ v = g i
  | .piece _, v => n ≤ 256 ∧ ∀ j, v j = (decide (j.val < n) && g (i + j))
  | .elem _, v => n = 256 ∧ v = (Masks.number g i 255 : ℕ)
  | .gate .., v => n = 256 ∧ number (ofFn v) = Masks.number g i 256
  | .mask _, v => n = 80 * 1280 ∧ ∀ j, v j = (Masks.number g (i + 80 * j) 80 : ℕ)
/-- A cell is this reading on any streams s of a set and t of a pair. In the table, a cell on the tape of the group of a set U is read from the signer's
stream of U, and a cell under a pair key on the tape of the signer and place p from the signer's stream of this pair. -/
def ReadsAll : Prop := ∀ (Γ : Family) (W : World Γ) b c, let x := W.spot b c
  (∀ s t : String → Bytes → Flow, OnSpot (bitsOf ((if onPair c then t else s) x.1.1 x.1.2)) x.2.1 x.2.2 c (W.cell b s t c)) ∧ ∀ r,
    (onPair c = false → ∀ U, OnSpot (bitsOf (W.K.ofSet x.1.1 x.1.2 U)) x.2.1 x.2.2 c (W.table b r (.inr (.read (W.L.group U) c)))) ∧
    (onPair c = true → ∀ p, OnSpot (bitsOf (W.K.ofPair x.1.1 x.1.2 p)) x.2.1 x.2.2 c (W.table b r (.inr (.read {W.L.S W.K.j, W.L.S p} c))))

end Refine.Pingo
