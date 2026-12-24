import Ml87.Common.Ladder.Proof.LowPart
import Ml87.Common.Tools.EntropyClash
-- A copy of `ShortLived.Proof.ManyEndKeys` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The end of the bound for many signers: two uniform key vectors seldom have one high part -/
noncomputable section
namespace ShortLived.Many.EndProof
open Common Common.Ladder Classical Finset Function
open scoped ENNReal

/-- At most 8,192 values have a given high part. -/
theorem cell_mass (j : Fin 1024) : mean (unif Fq) (fun x => ind (high₁ x = j)) ≤ 8192 / 8380417 := by
  have c : {x : Fq | high₁ x = j}.encard ≤ (8192 : ℕ) := by
    have sub : {x : Fq | high₁ x = j} ⊆ (fun k : Fin 8192 => ((j.val : ℤ) * 8192 - 4095 + k.val : ℤ) : Fin 8192 → Fq) '' Set.univ := by
      intro x hx
      obtain ⟨h0, h1⟩ := (high₁_iff x j).1 hx
      rw [hiOf_eq] at h1
      rw [loOf] at h0
      refine ⟨⟨((x.val : ℤ) - (j.val * 8192 - 4095)).toNat, by omega⟩, trivial, ?_⟩
      have : ((j.val : ℤ) * 8192 - 4095 + (((x.val : ℤ) - (j.val * 8192 - 4095)).toNat : ℤ)) = x.val := by omega
      exact (congrArg (Int.cast : ℤ → Fq) this).trans (by simp)
    refine (Set.encard_le_encard sub).trans ((Set.encard_image_le _ _).trans ?_)
    simp [Set.encard_univ]
  refine (mean_ind_mem_le (unif Fq) (ε := (8380417 : ℝ≥0∞)⁻¹) (fun a => ?_) _ 8192 c).trans (le_of_eq ?_)
  · simp [PMF.uniformOfFintype_apply, ZMod.card, q]
  · rw [div_eq_mul_inv]; norm_num
theorem cell_power : ((8192 : ℝ≥0∞) / 8380417) ^ 2048 ≤ 1 / 2 ^ 15357 := by
  have h : 8192 ^ 2048 * 2 ^ 15357 ≤ 8380417 ^ 2048 := by decide +kernel
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (by positivity) (by finiteness),
    one_div, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))]
  exact_mod_cast h
/-- A uniform key vector has a given high part with probability at most `2^-15357`. -/
theorem high_mass (c : Vec 8 (Fin 1024)) : mean (unif (Vec 8 Fq)) (fun t => ind (high t = c)) ≤ 1 / 2 ^ 15357 := by
  have := Entropy.each_events (fun _ : Fin (8 * 256) => unif Fq) univ (fun _ k x => high₁ x = c k) _ (fun _ _ _ => rfl)
    fun _ k => cell_mass (c k)
  rw [← unif_pi, card_univ, Fintype.card_fin] at this
  refine le_trans (mean_mono _ fun t _ => ind_mono fun h k _ => ?_) (this.trans cell_power)
  exact (high_form t k).symm.trans (congrFun h k)
/-- Two of the key vectors have one high part. -/
def Twins {U : ℕ} (K : Fin U → Vec 8 Fq) : Prop := ∃ i j, i ≠ j ∧ high (K i) = high (K j)
theorem twins_le (U : ℕ) : mean (each U fun _ => unif (Vec 8 Fq)) (fun K => ind (Twins K)) ≤ U ^ 2 / 2 ^ 15357 := by
  have one : ∀ x ∈ (univ : Finset (Fin U)).offDiag,
      mean (each U fun _ => unif (Vec 8 Fq)) (fun K => ind (high (K x.1) = high (K x.2))) ≤ 1 / 2 ^ 15357 := fun x hx => by
    have ne := (mem_offDiag.1 hx).2.2
    rw [mean_each_update _ x.1, mean_comm]
    refine mean_le _ fun K _ => ?_
    simp only [update_self, update_of_ne ne.symm]
    exact high_mass _
  calc _ ≤ mean (each U fun _ => unif (Vec 8 Fq)) (fun K => ∑ x ∈ (univ : Finset (Fin U)).offDiag,
        ind (high (K x.1) = high (K x.2))) := mean_mono _ fun K _ => le_trans (ind_mono fun ⟨i, j, ne, e⟩ =>
          ⟨(i, j), mem_offDiag.2 ⟨mem_univ _, mem_univ _, ne⟩, e⟩) (ind_exists_mem_le _ _)
    _ ≤ ∑ _x ∈ (univ : Finset (Fin U)).offDiag, (1 / 2 ^ 15357 : ℝ≥0∞) := (mean_sum ..).le.trans (sum_le_sum one)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one_div, offDiag_card, card_univ, Fintype.card_fin]
      gcongr
      exact_mod_cast (Nat.sub_le _ _).trans_eq (sq U).symm
end ShortLived.Many.EndProof
