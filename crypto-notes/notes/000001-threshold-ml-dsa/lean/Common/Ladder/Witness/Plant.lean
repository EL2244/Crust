import Common.Ladder.Proof.PlantGap
/-! # Controls for planting one target in all keys -/
noncomputable section
namespace Common.Ladder.Witness
open Classical Finset Function Regularity Regularity.Chars
open scoped BigOperators

/-- The width of the shift is the largest that the bound allows: at 4,090 a response that the verifier accepts can leave it. -/
def WiderShiftFails : Prop := ∃ c ∈ Ball, ∃ (z : Vec 5 Fq) (g : Vec 5 ℤ), size (centred z) < 524288 - 196 ∧ size g ≤ 4090 ∧
  724481 < size (centred (z - scale c (modq g)))
/-- The statistical term is needed: under the zero matrix a planted key is far from uniform. -/
def ZeroMatrixShows : Prop := 1 / 2 ≤ plantGap 0

theorem widerShiftFails : WiderShiftFails := by
  refine ⟨fun k => if k.val < 49 then 1 else 0, ?_, modq fun _ => 524091, fun _ => -4090, ?_, ?_, ?_⟩
  · rw [Ball, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun k => by split_ifs <;> simp, ?_⟩
    refine (congrArg card (filter_congr (q := fun i : Fin 256 => i.val < 49) fun i _ => by simp)).trans ?_
    rw [Fin.card_filter_val_lt]
    rfl
  · exact Nat.lt_succ_of_le ((size_modq _).trans (Ladder.size_le_iff.2 fun _ => le_rfl))
  · exact Ladder.size_le_iff.2 fun _ => le_rfl
  · refine lt_of_lt_of_le ?_ (le_size _ ⟨255, by norm_num⟩)
    have e : scale (fun k : Fin 256 => if k.val < 49 then (1 : ℤ) else 0) (fun _ => -4090 : Vec 5 ℤ) ⟨255, by norm_num⟩ =
        -200410 := by decide +kernel
    rw [scale_modq, ← Ladder.modq_sub, centred, centred_of (m := 724501) (by simp only [modq, Pi.sub_apply, e]; norm_num)
      (by norm_num) (by norm_num)]
    norm_num

theorem zeroMatrixShows : ZeroMatrixShows := by
  refine le_expect univ_nonempty fun t _ => le_trans ?_ (statDist_map _ _ high)
  refine le_trans ?_ (abs_apply_sub_le _ _ (high t))
  have z (g : Vec 5 ℤ) : plantedKey 0 t g = refill (high t) := by
    have : Mat.app 0 (modq g) = 0 := by funext k; simp [Mat.app, ringMul]
    rw [plantedKey, this, add_zero]
  have one : ((wideShift.bind (plantedKey 0 t)).map high) (high t) = 1 := by
    rw [funext z, PMF.bind_const, ← mean_ind_eq, mean_map, mean_congr _ fun u hu => ind_pos (high_refill hu), mean_const]
  have few : cellShare high₁ (high t) ≤ 1 / 2 := by
    have f (j : Fin 1024) : (#(inCell high₁ j) / Fintype.card Fq : ℝ) ≤ 1 / 2 := by
      have : cellWidth j ≤ 8192 := by unfold cellWidth; split_ifs <;> omega
      have : (cellWidth j : ℝ) ≤ 8192 := by exact_mod_cast this
      rw [inCell_eq, card_span _ (cellWidth_range j).2, ZMod.card, div_le_iff₀ (by norm_num [q])]
      norm_num [q]
      linarith
    rw [cellShare, ← mul_prod_erase _ _ (mem_univ ⟨0, by norm_num⟩)]
    have p (j : Fin 1024) : (0 : ℝ) ≤ #(inCell high₁ j) / Fintype.card Fq :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact (mul_le_of_le_one_right (p _) (prod_le_one₀ (fun _ _ => p _) fun _ _ =>
      (f _).trans (by norm_num))).trans (f _)
  rw [one, share_eq, ENNReal.toReal_one]
  exact le_trans (by linarith) (le_abs_self _)
end Common.Ladder.Witness
