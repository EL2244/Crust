import Rejected.FipsDec
open Finset Real
namespace Rejected
noncomputable section
open Classical

namespace Fips
theorem cast_inj {a b : ℤ} (h : (a : Zq) = (b : Zq)) (h1 : a - b < 8380417) (h2 : b - a < 8380417) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff', hq] at h
  omega

theorem cast_q : ((8380417 : ℤ) : Zq) = 0 := by
  rw [← hq, Int.cast_natCast]; exact ZMod.natCast_self q


theorem cast_val (r : Zq) : ((r.val : ℤ) : Zq) = r := by
  rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val r

theorem size_le {x : Zq} {y : ℤ} (h : x = (y : Zq)) : size x ≤ |y| := by
  have := ZMod.natAbs_min_of_le_div_two q x.valMinAbs y (by rw [ZMod.coe_valMinAbs, h]) (ZMod.natAbs_valMinAbs_le x)
  unfold size
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs y]
  exact_mod_cast this

theorem gD {γ2 : ℕ} (hγ : γ2 = (q - 1) / 88 ∨ γ2 = (q - 1) / 32) :
    ∃ D : ℤ, ((γ2 : ℤ) = 95232 ∧ D = 44) ∨ ((γ2 : ℤ) = 261888 ∧ D = 16) := by
  rw [q_val] at hγ
  rcases hγ with h | h
  · exact ⟨44, Or.inl ⟨by omega, rfl⟩⟩
  · exact ⟨16, Or.inr ⟨by omega, rfl⟩⟩
end Fips
open Fips

/-- The preimages of HighBits are intervals (the third value of lo gives the empty one), and LowBits is the offset. -/
theorem decomp_spec {γ2 : ℕ} (hγ : γ2 = (q - 1) / 88 ∨ γ2 = (q - 1) / 32) (h : Zq) :
    ∃ n lo : ℤ, (lo = -γ2 ∨ lo = -γ2 + 1 ∨ lo = γ2 + 1) ∧
      (∀ r : Zq, highBits γ2 r = h ↔ ∃ t ∈ Icc lo (γ2 : ℤ), r = ((2 * γ2 * n + t : ℤ) : Zq)) ∧
      ∀ t ∈ Icc lo (γ2 : ℤ), lowBits γ2 ((2 * γ2 * n + t : ℤ) : Zq) = t := by
  obtain ⟨D, hD⟩ := gD hγ
  have hD' : D ≤ 44 := by rcases hD with h | h <;> omega
  by_cases hn : ∃ n : ℤ, 0 ≤ n ∧ n < D ∧ h = (n : Zq)
  · obtain ⟨n, n0, n1, rfl⟩ := hn
    have key : ∀ t ∈ Icc (if n = 0 then -(γ2 : ℤ) else -γ2 + 1) (γ2 : ℤ),
        decompose γ2 ((2 * γ2 * n + t : ℤ) : Zq) = (n, t) := by
      intro t ht
      rw [mem_Icc] at ht
      rw [decompose_eq, ZMod.val_intCast, hq]
      exact decB hD n t n0 n1 ht.1 ht.2
    refine ⟨n, if n = 0 then -γ2 else -γ2 + 1, by split_ifs <;> simp, fun r => ⟨fun hr => ?_, ?_⟩, ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := decA hD r.val (by positivity) (val_lt r)
      rw [(bits_eq hD _).1] at hr
      rw [decompose_eq] at hr
      have e : (decI γ2 r.val).1 = n := cast_inj hr (by omega) (by omega)
      rw [e] at a3 a5
      refine ⟨(decI γ2 r.val).2, mem_Icc.2 ⟨a3, a4⟩, ?_⟩
      generalize (decI γ2 r.val).2 = t at a5
      rcases a5 with a5 | a5
      · rw [← a5, cast_val]
      · rw [← cast_val r, a5, Int.cast_add _ 8380417, cast_q, add_zero]
    · rintro ⟨t, ht, rfl⟩
      rw [(bits_eq hD _).1]
      rw [key t ht]
    · intro t ht
      rw [(bits_eq hD _).2]
      rw [key t ht]
  · refine ⟨0, γ2 + 1, by simp, fun r => ⟨fun hr => ?_, ?_⟩, ?_⟩
    · obtain ⟨a1, a2, -⟩ := decA hD r.val (by positivity) (val_lt r)
      rw [(bits_eq hD _).1] at hr
      rw [decompose_eq] at hr
      exact absurd ⟨_, a1, a2, hr.symm⟩ hn
    · rintro ⟨t, ht, -⟩
      rw [mem_Icc] at ht; omega
    · intro t ht
      rw [mem_Icc] at ht; omega

theorem card_ival {lo hi : ℤ} (h : hi - lo < q) : (ival q lo hi).card = (hi + 1 - lo).toNat := by
  rw [hq] at h
  unfold ival
  rw [card_image_of_injOn, Int.card_Icc]
  intro a ha b hb e
  rw [mem_coe, mem_Icc] at ha hb
  exact cast_inj e (by omega) (by omega)

end
end Rejected
