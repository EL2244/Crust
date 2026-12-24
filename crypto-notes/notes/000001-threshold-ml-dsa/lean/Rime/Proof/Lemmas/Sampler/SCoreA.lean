import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S.Core
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem gN_pos' {W : ℝ} (hW : 0 < W) (x : ℝ) : 0 < gN W x := by
  unfold gN; have := Real.pi_pos; positivity

theorem gN_four {V : ℝ} (hV : 0 < V) (y : ℝ) : gN (4 * V) (2 * y) = gN V y / 2 := by
  unfold gN
  have h1 : 2 * Real.pi * (4 * V) = 2 ^ 2 * (2 * Real.pi * V) := by ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h2 : -(2 * y) ^ 2 / (2 * (4 * V)) = -y ^ 2 / (2 * V) := by field_simp; ring
  rw [h2]; ring

theorem sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ (1 + 1 / 2 ^ 10) * a ^ 2 + 1025 * b ^ 2 := by
  nlinarith [sq_nonneg (a / 32 - 32 * b)]

theorem sum_le_classes (j : ℕ) (h : ℤ) (F : ℤ → ℝ) (hF : ∀ y, 0 ≤ F y)
    (hS : ∀ s : ℕ, s < 2 ^ j → Summable (fun g : ℤ => F ((s : ℤ) - h + 2 ^ j * g))) (Wn : Finset ℤ) :
    ∑ y ∈ Wn, F y ≤ ∑ s ∈ Finset.range (2 ^ j), ∑' g : ℤ, F ((s : ℤ) - h + 2 ^ j * g) := by
  have hpos : (0 : ℤ) < 2 ^ j := by positivity
  have hmaps : ∀ y ∈ Wn, ((y + h) % 2 ^ j).toNat ∈ Finset.range (2 ^ j) := by
    intro y _
    rw [Finset.mem_range]
    have h1 := Int.emod_lt_of_pos (y + h) hpos
    have h0 := Int.emod_nonneg (y + h) hpos.ne'
    have : (((y + h) % 2 ^ j).toNat : ℤ) < ((2 ^ j : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]; push_cast; exact h1
    exact_mod_cast this
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro s hs
  set S := Wn.filter (fun y => ((y + h) % 2 ^ j).toNat = s) with hSdef
  have key : ∀ y ∈ S, y = (s : ℤ) - h + 2 ^ j * ((y + h) / 2 ^ j) := by
    intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    have h0 : 0 ≤ (y + h) % 2 ^ j := Int.emod_nonneg _ hpos.ne'
    have hm : (y + h) % 2 ^ j = s := by rw [← hy']; exact (Int.toNat_of_nonneg h0).symm
    have := Int.emod_add_mul_ediv (y + h) (2 ^ j)
    linarith
  calc ∑ y ∈ S, F y = ∑ y ∈ S, F ((s : ℤ) - h + 2 ^ j * ((y + h) / 2 ^ j)) :=
        Finset.sum_congr rfl (fun y hy => by rw [← key y hy])
    _ = ∑ g ∈ S.image (fun y => (y + h) / 2 ^ j), F ((s : ℤ) - h + 2 ^ j * g) := by
        rw [Finset.sum_image]
        intro y1 h1 y2 h2 he
        rw [key y1 h1, key y2 h2]
        simp only at he
        rw [he]
    _ ≤ ∑' g : ℤ, F ((s : ℤ) - h + 2 ^ j * g) :=
        Summable.sum_le_tsum _ (fun g _ => hF _) (hS s (Finset.mem_range.1 hs))

end Rime.Lemmas.Sampler.S.Core
