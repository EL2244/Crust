import LowerBounds.Bytes.Leak.Proof
import Common.Tools.Ring
/-! # Witness and control

Where the response wraps, as in Schnorr's scheme, a uniform nonce leaks nothing, and the bound holds with equality. If the
challenge maps all key parts to one value, the claim fails, so it must be one to one. -/
noncomputable section
namespace LowerBounds.Bytes.Leak.Witness
open Finsupp Real

/-- A uniform bit. -/
def bit : ZMod 2 →₀ ℝ := equivFunOnFinite.symm fun _ => 1 / 2
theorem bit_support : bit.support = Finset.univ := Finset.eq_univ_of_forall fun _ => mem_support_iff.2 (by simp [bit])
theorem bit_dist : IsDist bit := ⟨fun _ => by simp [bit], by rw [Finsupp.sum, bit_support]; simp [bit]⟩
theorem conv_bit : conv bit bit = bit := Finsupp.ext fun w => by rw [conv_apply, bit_support]; simp [bit]
theorem entropy_bit : entropy bit = log 2 := by
  rw [entropy, Finsupp.sum, bit_support]; simp [bit, negMulLog]

/-- A response modulo 2 under a uniform nonce takes two values and leaks nothing, and the key part has entropy `log 2`. -/
theorem wraps : IsDist bit ∧ (response (.id _) bit bit).support.card ≤ 2 ∧ leak (.id _) bit bit = 0 ∧
    entropy (sumOf (List.replicate 2 bit)) = log 2 := by
  refine ⟨bit_dist, (Finset.card_le_univ _).trans (by simp), ?_, ?_⟩
  · rw [leak_eq _ bit_dist bit_dist, AddMonoidHom.coe_id, mapDomain_id, conv_bit, sub_self]
  · exact (congrArg entropy ((congrArg (conv bit) (conv_one bit)).trans conv_bit)).trans entropy_bit

/-- Control: under the zero map and a fixed nonce the response takes one value, and yet the key part has entropy. -/
theorem injective_needed : (response (0 : ZMod 2 →+ ZMod 2) bit (single 0 1)).support.card ≤ 1 ∧
    ¬ entropy (sumOf (List.replicate 1 bit)) - log (1 : ℕ) ≤ (0 : ℕ) * leak (0 : ZMod 2 →+ ZMod 2) bit (single 0 1) := by
  refine ⟨Finset.card_le_one.2 fun a ha b hb => ?_, ?_⟩
  · have : ∀ x ∈ (response (0 : ZMod 2 →+ ZMod 2) bit (single 0 1)).support, x = 0 := fun x hx => by_contra fun h =>
      mem_support_iff.1 hx (by
        rw [response, both_apply, support_single_ne_zero _ one_ne_zero]; simp [Ne.symm h])
    rw [this a ha, this b hb]
  · rw [show sumOf (List.replicate 1 bit) = bit from conv_one bit, entropy_bit]
    simpa using log_pos one_lt_two

/-- The product with a challenge is an additive map. -/
theorem times_exists (c : Fin 256 → ℤ) : ∃ times : Common.Vec 5 ℤ →+ Common.Vec 5 ℤ, ∀ u, times u = Common.scale c u :=
  ⟨(Common.scaleLin ℤ 5 c).toAddMonoidHom, fun _ => rfl⟩

end LowerBounds.Bytes.Leak.Witness
