import Rust.GlazeSamples.Funs
import Refine.GlazeLasting.Statement.Values
import Refine.MoulinUnaided.Statement.Ring
/-! # The constants and the form of a store (section 2 of specs/glaze-lasting-samples.md, with Table 1 of specs/glaze-lasting.md) -/
namespace Refine.GlazeSamples
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples
open MoulinUnaided.Ring (big)
open params.Form (SAMPLES)

/-- The constant is Chain(n; extra). -/
def Chained (c : Result glaze_lasting.params.Chain) (n : ℕ) (extra : ℤ) : Prop := c ⦃ r => r.draws.val = n ∧ big r.extra = extra ⦄
/-- **The numbers are those of the tables.** -/
def Params.Numbers : Prop := open params in
  nats [DEGREE, COLUMNS, CHUNK, SHIFTS, STRIDE, HASHED, TOSSED, OWN_LANES, MOST_GROUPS, MOST_PARTIES, TIE_LANES, BASE] =
    [256, 20, 28, 256, 97, 5, 2, 4, 64, 32, 12, 216] ∧
  nats [STEP, DIFFERENCE_BITS, LONG_BITS, TIE_BITS] = [11, 14, 24, 24] ∧ LARGEST.val = 1024 ∧ MARGIN.val = 47 * 10 ^ 9 ∧
  MOST_SETUPS ⦃ r => r.val = 2 ^ 10 ⦄ ∧
  Chained (.ok LIFT) 13 0 ∧ Chained (.ok TIE) 18 0 ∧ Chained (.ok OWN) 1 0 ∧ Chained LEAF 1 10 ∧ Chained ERROR 6 70400 ∧ Chained DITHER 11 (305 * 10 ^ 6)
/-- **The form has ranks 32 and 39, depths 6 and 5 and the bytes 2, 32, 39, 6, 5, and no other bytes give a form.** -/
def Params.Formed : Prop :=
  params.Form.impl.rank SAMPLES ⦃ r => r.val = 32 ⦄ ∧ params.Form.impl.own SAMPLES ⦃ r => r.val = 39 ⦄ ∧ SAMPLES.long ⦃ r => r.val = 9984 ⦄ ∧
  params.Form.impl.depths SAMPLES ⦃ r => nats r.val = [6, 5] ⦄ ∧ SAMPLES.digit ⦃ r => r.val = 11 ⦄ ∧ SAMPLES.keyed ⦃ r => r.val = 8192 ⦄ ∧
  SAMPLES.dealt ⦃ r => r.val = 143360 ⦄ ∧ SAMPLES.bytes ⦃ r => bytes r.val = [2, 32, 39, 6, 5] ⦄ ∧
  ∀ b : Slice U8, params.Form.read b ⦃ r => r = if bytes b.val = [2, 32, 39, 6, 5] then some SAMPLES else none ⦄
def Params.Claim : Prop := Params.Numbers ∧ Params.Formed

end Refine.GlazeSamples
