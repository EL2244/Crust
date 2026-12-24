import Digest.Statement

/-! # The secret of a planted table is a trapdoor -/

namespace Digest

open Finset Matrix

/-- A coefficient from CBD_η is at most η in size. -/
theorem small_within {η : ℕ} (b : Coins η) : Within (-η) η (small b) := by
  intro u
  have one : ∀ i, |((b u i).1.toNat : ℤ) - (b u i).2.toNat| ≤ 1 := fun i => by
    rcases b u i with ⟨_ | _, _ | _⟩ <;> simp
  have := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => one i)
  simpa [small, abs_le] using this

theorem worldTrapdoor : WorldTrapdoor := by
  intro A ι _ _ _ K T addr s j hw inj hj hs
  rw [world, PMF.support_map] at hw
  obtain ⟨z, -, hz⟩ := hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
  refine ⟨hj, hs, fun r t => small_within (η := 1) _, fun i hi => ?_⟩
  refine ⟨.of fun r c => small ((z.2 (addr i) c).2 r), fun r c => small_within (η := 6) _, ?_⟩
  have same : addr i = addr j ↔ i = j := ⟨inj hi hj, congrArg addr⟩
  ext1 r c
  simp only [shift, Equiv.coe_addRight, Pi.add_apply, Pi.single_apply, same, stack, red, lwe,
    toRows₂_apply, toRows₁_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply]
  split_ifs <;> simp only [fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply, add_zero]

end Digest
