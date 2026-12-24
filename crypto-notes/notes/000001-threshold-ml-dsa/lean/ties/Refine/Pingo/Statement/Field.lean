import Refine.Pingo.Statement.Values
/-! # The field of the check -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field

/-- The four operations are those of the integers modulo the prime of the model, and == compares elements. -/
def Computes : Prop := ∀ a b : Fe, Canon a → Canon b →
  Fe.Insts.CoreOpsArithAddFeFe.add a b ⦃ r => Is r (fe a + fe b) ⦄ ∧ Fe.Insts.CoreOpsArithSubFeFe.sub a b ⦃ r => Is r (fe a - fe b) ⦄ ∧
  Fe.Insts.CoreOpsArithMulFeFe.mul a b ⦃ r => Is r (fe a * fe b) ⦄ ∧ Fe.Insts.CoreOpsArithNegFe.neg a ⦃ r => Is r (-fe a) ⦄ ∧
  Fe.inverse a ⦃ r => Is r (fe a)⁻¹ ⦄ ∧ Fe.Insts.CoreCmpPartialEqFe.eq a b ⦃ r => (r = true ↔ fe a = fe b) ⦄

/-- Integers, words and bytes enter as their residues, and of_words clears the top bit first. of_stream is the model's reading of 32 bytes, decode refuses just the
numbers from the prime on, and encode writes the least residue. -/
def Enters : Prop := Is Fe.ZERO 0 ∧ Is Fe.ONE 1 ∧ (∀ x, Fe.small x ⦃ r => Is r x.val ⦄) ∧ (∀ x, Fe.signed x ⦃ r => Is r x.val ⦄) ∧
  (∀ w, Fe.of_words w ⦃ r => Is r (whole w % 2 ^ 255 : ℕ) ⦄) ∧ (∀ t, Fe.of_wide t ⦃ r => Is r (Nat.ofDigits (2 ^ 64) (nats t.val) : ℕ) ⦄) ∧
  (∀ b, Fe.of_stream b ⦃ r => Is r (Folding.fe (fixed 32 b.val)) ⦄) ∧
  (∀ b, Fe.decode b ⦃ r => r.map fe = getF (bytes b.val) ∧ ∀ x ∈ r, Canon x ⦄) ∧
  ∀ a, Canon a → Fe.encode a ⦃ r => bytes r.val = putF (fe a) ⦄

def Arithmetic : Prop := Computes ∧ Enters

end Refine.Pingo
