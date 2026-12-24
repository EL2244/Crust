import Refine.MoulinMajorityFull.Proof.PackedDealFits
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} {t : MoulinMajority.Task G}

theorem dealings_le (ht : Ok t) : ceilDiv (count t false).1 (Packed.width t) ≤ 2 ^ 21 ∧
    ceilDiv (count t true).1 (Packed.width t) ≤ 2 ^ 21 ∧ ceilDiv (count t true).2 (Packed.width t) ≤ 2 ^ 21 ∧ coverDealings t ≤ 2 ^ 21 := by
  have hb := bounds ht
  have hw := hb.1
  have hB : polysPerVector t ≤ 11 * 128 * 32 := by
    show 11 * polysPerUnit t * t.attempts ≤ 11 * 128 * 32
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hb.2.2.2.2.2.2.2.1) hb.2.2.2.2.2.2.2.2.2.2.1
  have hT := hb.2.2.2.2.2.2.2.2.2.2.2
  have hmx := mixing_le ht
  have htd := tied_le ht
  have hca := cands_le ht
  have h12 := k12_le ht
  refine ⟨?_, ?_, ?_, coverings_le ht⟩
  · rw [count_plain, show Packed.width t * mixing t + (22 * polysPerVector t + 764 * attemptGroups t) + (3 * polysPerVector t + 1929 * attemptGroups t) + 24 =
      Packed.width t * mixing t + (22 * polysPerVector t + 764 * attemptGroups t + (3 * polysPerVector t + 1929 * attemptGroups t) + 24) by ring,
      per_mul_add hw]
    have := per_le_self (22 * polysPerVector t + 764 * attemptGroups t + (3 * polysPerVector t + 1929 * attemptGroups t) + 24) _ hw
    omega
  · rw [count_kept, per_mul_add hw]
    have := per_le_self (2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2) _ hw
    have htX : tied t ≤ 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t := per_le_self _ _ hw
    have e1 : t.slots * (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) = 11 * (polysPerUnit t * t.slots * t.candidates) + 242 * (attemptGroups t * t.slots) := by ring
    have e2 : polysPerUnit t * t.slots * t.candidates ≤ 319 * 40 := Nat.mul_le_mul (by have := hb.2.2.2.2.2.2.2.2.1; have := hb.2.2.2.2.2.1; omega) hca
    have e3 : attemptGroups t * t.slots ≤ 16 * 63 := Nat.mul_le_mul hT hb.2.2.2.2.2.1
    have e4 : t.slots * tied t ≤ t.slots * (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) := Nat.mul_le_mul_left _ htX
    have := hb.2.2.2.2.2.2.2.2.2.2.1
    omega
  · rw [count_kept_q]
    have := per_le_self (2816 * t.candidates + 32) _ hw
    omega
end Refine.MoulinMajorityFull.Packed
