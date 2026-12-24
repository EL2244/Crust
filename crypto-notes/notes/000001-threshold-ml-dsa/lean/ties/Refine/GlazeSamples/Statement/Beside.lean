import Refine.GlazeSamples.Statement.Wide
import Refine.GlazeLasting.Statement.Plan
import Refine.GlazeJoined.Statement.Steps
/-! # Messages beside the channel and the bits of a product (sections 1 and 2 of specs/glaze-lasting-samples.md) -/
noncomputable section
namespace Refine.GlazeSamples
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Finset
open Common (Bytes)
open Glaze (Words64)

/-- The bytes that a span cuts. -/
def spanned (b : Bytes) (s : Usize × Usize) : Bytes := (b.drop s.1.val).take (s.2.val - s.1.val)
/-- **A message follows its length in two bytes**, modulo 2^16, and spans finds the messages that fill the bytes, on all bytes. -/
class Beside.Laws : Prop where
  put : ∀ (m : Slice U8) (out : alloc.vec.Vec U8), out.length + m.length + 2 ≤ Usize.max →
    beside.put m out ⦃ r => bytes r.val = bytes out.val ++ Glaze.two m.length ++ bytes m.val ⦄
  spans : ∀ (b : Slice U8) (n : Usize), b.length < 2 ^ 40 → beside.spans b n ⦃ o =>
    o.map (·.val.map (spanned (bytes b.val))) = GlazeJoined.Pool.framed n.val (bytes b.val) ∧
      ∀ v ∈ o, v.val.length = n.val ∧ ∀ s ∈ v.val, s.1.val ≤ s.2.val ∧ s.2.val ≤ b.val.length ⦄
def Beside.Claim : Prop := Words64 → Beside.Laws

/-- A share of a product has the bits of the lasting key. -/
def Bits : Prop := ∀ s : Usize, 2 ≤ s.val → s.val ≤ 32 → params.product_bits s ⦃ r => r.val = GlazeLasting.productBits s.val ⦄

end Refine.GlazeSamples
