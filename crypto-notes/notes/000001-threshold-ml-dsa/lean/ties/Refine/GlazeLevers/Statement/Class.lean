import Rust.GlazeLevers.Funs
import Refine.GlazeLasting.Statement.Streams
/-! # The classes (section 2 of specs/glaze-lasting-levers.md) -/
namespace Refine.GlazeLevers
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers
open GlazeLasting (IsChain)
open MoulinUnaided.Ring (big)

/-- A row of Table 1. A pair stands for a chain. -/
structure Kind where
  (number slots rows cut zBits f : ℕ)
  (noise projection product lane : ℕ × ℕ)
  betaZ : ℕ
def kind : class.Class → Kind
  | .A => ⟨1, 4096, 47, 59, 74, 27, (19, 43 * 2 ^ 45), (24, 5 * 2 ^ 60), (45, 197 * 2 ^ 114), (38, 253 * 2 ^ 97), 65 * 2 ^ 141⟩
  | .B => ⟨2, 16384, 57, 60, 76, 24, (18, 75 * 2 ^ 42), (23, 39 * 2 ^ 57), (44, 43 * 2 ^ 116), (38, 183 * 2 ^ 96), 143 * 2 ^ 144⟩
  | .C => ⟨3, 65536, 67, 60, 77, 22, (18, 99 * 2 ^ 40), (23, 37 * 2 ^ 57), (44, 33 * 2 ^ 116), (38, 183 * 2 ^ 96), 161 * 2 ^ 146⟩
  | .HashedA => ⟨4, 4096, 70, 59, 74, 28, (19, 43 * 2 ^ 45), (24, 181 * 2 ^ 55), (45, 181 * 2 ^ 114), (38, 253 * 2 ^ 97), 173 * 2 ^ 140⟩
  | .HashedB => ⟨5, 16384, 85, 60, 76, 25, (18, 75 * 2 ^ 42), (23, 5 * 2 ^ 60), (44, 165 * 2 ^ 114), (38, 183 * 2 ^ 96), 3 * 2 ^ 150⟩
  | .HashedC => ⟨6, 65536, 99, 60, 77, 23, (18, 99 * 2 ^ 40), (23, 19 * 2 ^ 58), (44, 2 ^ 121), (38, 183 * 2 ^ 96), 27 * 2 ^ 149⟩
/-- The cap on slots. -/
def cap (c : class.Class) : ℕ := (kind c).slots

class Class.Laws : Prop where
  number : ∀ c : class.Class, c.number ⦃ r => r.val = (kind c).number ⦄
  hashed : ∀ c : class.Class, c.hashed ⦃ r => r = true ↔ 4 ≤ (kind c).number ⦄
  constants : ∀ c : class.Class, c.constants ⦃ r => r.slots.val = cap c ∧ r.rows.val = (kind c).rows ∧ r.cut.val = (kind c).cut ∧
    r.z_bits.val = (kind c).zBits ∧ r.gram.val = (kind c).f ∧ IsChain r.noise (kind c).noise.1 (kind c).noise.2 ∧
    IsChain r.projection (kind c).projection.1 (kind c).projection.2 ∧ IsChain r.product (kind c).product.1 (kind c).product.2 ∧
    IsChain r.lane (kind c).lane.1 (kind c).lane.2 ∧ big r.beta_z = (kind c).betaZ ∧ big r.lane_bound = 2 ^ 111 ⦄

/-- **The six classes have the numbers and constants of Table 1.** -/
def Class.Claim : Prop := Class.Laws
end Refine.GlazeLevers
