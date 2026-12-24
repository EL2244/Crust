import SeedEngine.Specified.Proof.Refused
import SeedEngine.Specified.Witness.Size

/-! # An instance at `2¹²⁸` calls that read -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common SeedEngine.Witness

/-- **The premises in `Met` give the price at any number of calls that read,** up to `2¹²⁸`. -/
theorem Met.anyReads {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {X : E.Profile} {M z N p m}
    (h : Met S P X M z N p m) (m' : ℕ) (hm : m' ≤ 2 ^ 128) :
    Specified.price Y X z N p m' < 1 / 2 ^ 120 + 1 / 2 ^ 128 + E.perStep * m' * z.δ :=
  let ⟨a, b, d, e, f⟩ := h.numbers
  Proof.priceRefused E Y X 256 (.inr h.paired.1) h.paired.2 z N p m' a b d e f h.capped.1 hm h.types.1 h.types.2.1 h.types.2.2

set_option exponentiation.threshold 600 in
/-- **At `2¹²⁸` calls that read, with both moduli and the spares of the specification.** In the instances of `keccak_met` and `aes_met` the figure of `WholeAtPrice` is
under `2⁻¹¹⁹`. -/
theorem reads_met (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool) [Fact (Z.N ≤ 31)] (n h₁ h₂ h₃) :
    Met (keccak Z pick) (setUp (keccak Z pick) n h₁ h₂ h₃) (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120) ∧
    Met (aes Z pick) (setUp (aes Z pick) n h₁ h₂ h₃) (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120) ∧
    ∃ c, Specified.price (hashing Z) (profile Z pick) sizes caps (2 ^ 126) (2 ^ 128) < c ∧ c + 1 / 2 ^ 124 < 1 / 2 ^ 119 := by
  have a := (keccak_met Z pick n h₁ h₂ h₃ (Classical.arbitrary _)).1
  refine ⟨a, (aes_met Z pick n h₁ h₂ h₃ 1 (Classical.arbitrary _)).1, _, a.anyReads _ le_rfl, ?_⟩
  have x : ((G Z).perStep : ℝ) ≤ 2 ^ 14 := by exact_mod_cast perStep_le Z
  have y : ((G Z).perStep : ℝ) * (2 ^ 128 : ℕ) * sizes.δ ≤ 2 ^ 14 * (2 ^ 128 : ℕ) * sizes.δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x (Nat.cast_nonneg _)) (by norm_num [sizes])
  exact lt_of_le_of_lt (add_le_add (add_le_add le_rfl y) le_rfl) (by norm_num [sizes])

end SeedEngine.Specified.Witness.Size
