import Ml87.Glaze.Moulin.Proof.Engine.FactsPrime
import Ml87.Glaze.Moulin.Proof.Engine.FactsStrandRing
import Ml87.Glaze.Moulin.Proof.Engine.FactsUnitCore
-- A copy of `Moulin.Proof.Engine.FactsUnit`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {y : O}

theorem unit_of_small_prime {p : ℕ} (hp : p.Prime) (h17 : p % 32 = 17) (hbig : 10321920 < p) (hy : In 128 y)
    (hs : size y ≤ 2) (h0 : y ≠ 0) : ∃ u, In 128 u ∧ Cong p (y * u) 1 := by
  have h : 128 * 128 = 16384 := by norm_num
  have hd : 128 ∣ 16384 := by norm_num
  obtain ⟨z, hz⟩ : ∃ z : Facts.R 128, z = Facts.ofCo 128 fun m => co y (128 * m) := ⟨_, rfl⟩
  have hup : Facts.up h z = y := by
    refine Facts.ext fun i hi => ?_
    rw [Facts.c_up, hz, Facts.c_ofCo, ← Facts.co_eq]
    by_cases hi' : 128 ∣ i
    · rw [if_pos hi', if_pos (by omega), Nat.mul_div_cancel' hi']
    · rw [if_neg hi', (In_iff hd).mp hy i hi']
  obtain ⟨u, w, hw⟩ := Facts.Short.unit_core hp h17 hbig z (Facts.sizeN_le_iff.mpr fun i => by
    rw [hz, Facts.c_ofCo]
    split_ifs
    · exact (natAbs_le_size _ _).trans hs
    · simp) fun hz0 => h0 (by rw [← hup, hz0, map_zero])
  refine ⟨Facts.up h u, (In_iff hd).mpr fun i hi => by rw [Facts.co_eq, Facts.c_up, if_neg hi], Facts.up h w, ?_⟩
  rw [← hup, ← map_mul, ← map_one (Facts.up h), ← map_sub, hw, map_mul, map_natCast]

theorem unit_of_small (hy : In 128 y) (hs : size y ≤ 2) (h0 : y ≠ 0) (g : Fin 4) :
    ∃ u, In 128 u ∧ Cong (![π0, π1, π2, π3] g) (y * u) 1 := by
  fin_cases g
  · exact unit_of_small_prime prime_π0 (by norm_num) (by norm_num) hy hs h0
  · exact unit_of_small_prime prime_π1 (by norm_num) (by norm_num) hy hs h0
  · exact unit_of_small_prime prime_π2 (by norm_num) (by norm_num) hy hs h0
  · exact unit_of_small_prime prime_π3 (by norm_num) (by norm_num) hy hs h0

theorem unit_mul_of_coprime {M N : ℕ} (hMN : Nat.Coprime M N) (hM : ∃ u, In 128 u ∧ Cong M (y * u) 1)
    (hN : ∃ u, In 128 u ∧ Cong N (y * u) 1) : ∃ u, In 128 u ∧ Cong (M * N) (y * u) 1 := by
  have hd : 128 ∣ 16384 := by norm_num
  obtain ⟨u, hu, w, hw⟩ := hM
  obtain ⟨u', hu', w', hw'⟩ := hN
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hMN
  have hab' : (a : O) * M + b * N = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → O) hab
  refine ⟨(b * N : ℤ) • u + (a * M : ℤ) • u', (hu.smul hd _).add hd (hu'.smul hd _), b * w + a * w', ?_⟩
  simp only [zsmul_eq_mul]
  push_cast
  linear_combination (b * N : O) * hw + (a * M : O) * hw' + hab'

theorem unit_of_small_Q (hy : In 128 y) (hs : size y ≤ 2) (h0 : y ≠ 0) : ∃ u, In 128 u ∧ Cong Q (y * u) 1 :=
  unit_mul_of_coprime coprime_QK_π3 (unit_mul_of_coprime coprime_π01_π2
    (unit_mul_of_coprime coprime_π0_π1 (unit_of_small hy hs h0 0) (unit_of_small hy hs h0 1)) (unit_of_small hy hs h0 2))
    (unit_of_small hy hs h0 3)
end Moulin.Engine
