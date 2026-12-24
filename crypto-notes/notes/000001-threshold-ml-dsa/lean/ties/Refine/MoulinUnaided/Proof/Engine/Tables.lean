import Refine.MoulinUnaided.Statement.EnginePath
/-! # The samplers of the specification are the model's, and the rule on draws sees their widths -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Finset Common
open Refine.MoulinUnaided.Wire (Calls Stream)

/-- A table as a function of 16 bytes. -/
def ofBytes (s : ℝ) (K : ℕ) (v : Fin 16 → Fin 256) : ℤ :=
  let x := ∑ i, (v i).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 K | x / 2 < Moulin.Sampler.c s K 16 k}
  if x % 2 = 1 then -size else size
theorem table_eq {Q' : Type} {R : Q' → Type} (s K) : (Moulin.Engine.table s K 16 : Coin.Prog Q' R ℤ) = ofBytes s K <$> Coin.unif _ := rfl
theorem gauss_eq (s K f t) : gauss s K f t = ofBytes s K fun b => f (16 * t + b) := rfl
theorem tables : Tables := by
  refine ⟨ofBytes, fun G => ⟨table_eq .., fun n last => ?_⟩, fun H dk title k i => ⟨gauss_eq .., fun n last => ?_⟩⟩
  · simp only [Moulin.Engine.Dist.built, table_eq]
  · simp only [chain, gauss_eq]
/-- Calls whose streams are all 0. -/
def silent : Calls := ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0⟩
/-- The value of a table on zero bytes. -/
def tail : ℤ := #{k ∈ Icc 1 155 | 0 < Moulin.Sampler.c 13.2 155 16 k}
theorem gauss0 (t) : gauss 13.2 155 (fun _ => 0) t = tail := by
  have : ∑ i : Fin 16, ((fun _ => 0 : Stream) (16 * t + i)).val * 256 ^ i.val = 0 := sum_eq_zero fun i _ => Nat.zero_mul _
  unfold gauss tail
  dsimp only
  rw [this, if_neg (by decide)]
theorem m_pos : 0 < Moulin.Sampler.m 13.2 155 16 1 := by
  unfold Moulin.Sampler.m
  rw [Nat.floor_pos]
  have r1 : (1 / 2 : ℝ) ≤ Moulin.Sampler.r 13.2 1 := by
    unfold Moulin.Sampler.r
    refine le_trans ?_ (Real.add_one_le_exp _)
    norm_num
  have rle (k : ℕ) : Moulin.Sampler.r 13.2 k ≤ 1 := by
    unfold Moulin.Sampler.r
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by have := sq_nonneg (k : ℝ); linarith) (by positivity)
  have z : Moulin.Sampler.Z 13.2 155 ≤ 311 := by
    unfold Moulin.Sampler.Z
    have := Finset.sum_le_card_nsmul (Icc 1 155) (Moulin.Sampler.r 13.2) 1 fun k _ => rle k
    simp at this; linarith
  have zp : 0 < Moulin.Sampler.Z 13.2 155 := by
    unfold Moulin.Sampler.Z
    have : 0 ≤ ∑ k ∈ Icc 1 155, Moulin.Sampler.r 13.2 k := sum_nonneg fun k _ => (Real.exp_pos _).le
    linarith
  rw [le_div_iff₀ zp]
  have : (622 : ℝ) ≤ 256 ^ 16 := by norm_num
  nlinarith
theorem tail_pos : 0 < tail := by
  unfold tail
  have : (1 : ℕ) ∈ ({k ∈ Icc 1 155 | 0 < Moulin.Sampler.c 13.2 155 16 k} : Finset ℕ) := by
    simp only [mem_filter, mem_Icc]
    refine ⟨by omega, lt_of_lt_of_le m_pos ?_⟩
    exact single_le_sum (f := Moulin.Sampler.m 13.2 155 16) (fun _ _ => Nat.zero_le _) (by simp)
  exact_mod_cast card_pos.2 ⟨1, this⟩
theorem chain0 (dk n last title k i) : chain silent dk n last title k i = ((Moulin.Sampler.weights n last).sum : ℕ) * tail := by
  have : ∀ a b, stream silent dk a b = fun _ => 0 := fun _ _ => rfl
  simp only [chain, this, gauss0, ← sum_mul]
  congr 1
  rw [← Nat.cast_sum]; congr 1
  exact Fin.sum_univ_getElem _
theorem sees (keys dk title k i) : ¬ (Sampled silent keys).draw (.wide 45 0) (chain silent dk 45 1 title k i) := by
  rintro ⟨dk', -, t, k', i', h⟩
  dsimp only at h
  rw [chain0, chain0] at h
  have := mul_right_cancel₀ tail_pos.ne' h
  have := Nat.cast_injective this
  simp [Moulin.Sampler.weights] at this
theorem not_mute (keys) : ¬ (Sampled silent keys).draw (.wide 3 0) 0 := by
  rintro ⟨dk', -, t, k', i', h⟩
  dsimp only at h
  rw [chain0] at h
  have := (mul_eq_zero.1 h.symm).resolve_right tail_pos.ne'
  simp [Moulin.Sampler.weights, List.range', Moulin.Sampler.w] at this
theorem tells : Tells := ⟨silent, fun keys => ⟨not_mute keys, sees keys⟩⟩
end Refine.MoulinUnaided.Engine
