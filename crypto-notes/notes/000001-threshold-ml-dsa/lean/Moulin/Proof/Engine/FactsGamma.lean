import Moulin.Engine.Party
import Moulin.Proof.Engine.FactsEmb
import Moulin.Proof.Engine.FactsUnit
noncomputable section
namespace Moulin.Engine
open Classical Finset

def gammaPlace (c : Coin3) (i : Fin 32) : ℕ := 128 * (c.1 (i.castLE (by omega))).val
theorem gammaPlace_lt (c : Coin3) (i : Fin 32) : gammaPlace c i < 16384 := by
  have := (c.1 (i.castLE (by omega))).isLt
  unfold gammaPlace
  omega
theorem gammaPlace_injective (c : Coin3) : Function.Injective (gammaPlace c) := fun i j h =>
  Fin.castLE_injective _ (c.1.injective (Fin.ext (Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 128) h)))
theorem co_gamma (c : Coin3) (n : ℕ) :
    co (challenge c) n = ∑ i, (if c.2 i then -1 else 1) * if n = gammaPlace c i then 1 else 0 := by
  rw [challenge, co_sum]
  exact sum_congr rfl fun i _ => by rw [co_smul]; exact congrArg _ (co_Z_pow (gammaPlace_lt c i) n)
theorem natAbs_co_gamma (c : Coin3) (n : ℕ) : (co (challenge c) n).natAbs = if n ∈ univ.image (gammaPlace c) then 1 else 0 := by
  rw [co_gamma]
  by_cases h : n ∈ univ.image (gammaPlace c)
  · obtain ⟨i, -, rfl⟩ := mem_image.mp h
    rw [if_pos h, sum_eq_single i (fun j _ hj => by rw [if_neg ((gammaPlace_injective c).ne hj.symm), mul_zero])
      (by simp), if_pos (rfl : gammaPlace c i = gammaPlace c i)]
    split_ifs <;> rfl
  · have hn (i : Fin 32) : n ≠ gammaPlace c i := fun hn => h (mem_image.mpr ⟨i, mem_univ _, hn.symm⟩)
    rw [if_neg h, sum_eq_zero fun i _ => by rw [if_neg (hn i), mul_zero]]
    rfl

theorem In_gamma (c : Coin3) : In 128 (challenge c) := by
  have hd : 128 ∣ 16384 := by norm_num
  exact In_sum hd _ _ fun i _ => (In_Z_pow hd (dvd_mul_right _ _)).smul hd _
theorem size_gamma (c : Coin3) : size (challenge c) ≤ 1 := size_le_iff.mpr fun n => by
  rw [natAbs_co_gamma]
  split_ifs <;> omega
theorem len1_gamma (c : Coin3) : len1 (challenge c) = 32 := by
  have h : univ.image (gammaPlace c) ⊆ range 16384 := fun n hn => by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (gammaPlace_lt c i)
  rw [len1, sum_congr rfl fun n _ => natAbs_co_gamma c n, sum_ite_mem, inter_eq_right.mpr h, sum_const,
    card_image_of_injective _ (gammaPlace_injective c), card_univ, Fintype.card_fin, smul_eq_mul]
theorem lenSq_gamma (c : Coin3) : lenSq (challenge c) = 32 := by
  have h (n : ℕ) : co (challenge c) n ^ 2 = ((co (challenge c) n).natAbs : ℤ) := by
    rw [← Int.natAbs_sq, natAbs_co_gamma]
    split_ifs <;> rfl
  rw [lenSq, sum_congr rfl fun n _ => h n, ← Nat.cast_sum]
  exact congrArg Nat.cast (len1_gamma c)
theorem size_gamma_sub (c c' : Coin3) : size (challenge c - challenge c') ≤ 2 :=
  (size_sub_le _ _).trans (add_le_add (size_gamma c) (size_gamma c'))
theorem size_gamma_mul (c : Coin3) (y : O) : size (challenge c * y) ≤ 32 * size y := len1_gamma c ▸ size_mul_le _ y
theorem size_gamma_sub_mul (c c' : Coin3) (y : O) : size ((challenge c - challenge c') * y) ≤ 64 * size y := by
  have h := size_sub_le (challenge c * y) (challenge c' * y)
  have := size_gamma_mul c y
  have := size_gamma_mul c' y
  rw [sub_mul]
  omega
theorem embed_gamma (c : Coin3) (k : ℕ) : ‖embed (challenge c) k‖ ≤ 32 := by
  have h := norm_embed_le (challenge c) k
  rwa [len1_gamma, Nat.cast_ofNat] at h
theorem lenSq_gamma_mul (c : Coin3) (y : O) : lenSq (challenge c * y) ≤ 1024 * lenSq y := by
  have h := lenSq_mul_le_of (x := challenge c) (b := 1024) (fun k _ => by
    have := embed_gamma c k
    have := norm_nonneg (embed (challenge c) k)
    nlinarith) y
  exact_mod_cast h
theorem gamma_sub_unit {c c' : Coin3} (h : challenge c ≠ challenge c') :
    ∃ u, In 128 u ∧ Cong Q ((challenge c - challenge c') * u) 1 :=
  unit_of_small_Q ((In_gamma c).sub (by norm_num) (In_gamma c')) (size_gamma_sub c c') (sub_ne_zero.mpr h)
end Moulin.Engine
