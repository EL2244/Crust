import SeedEngine.Proof.Pages
import SeedEngine.Proof.HonestFigures
/-! The bound with pages at the sizes of the designs. -/
noncomputable section
namespace SeedEngine.Proof.Pages
open Common Finset Function Classical Setting

theorem cost_small (G : Setting) (hd : Fintype.card G.Dg = 2 ^ 512) (N : Counts) (m : ℕ) (hn : N.hashes + N.steps + m ≤ 2 ^ 129)
    {δ : ℝ} (h₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 260) : 2 * G.pageCost N m δ < 1 / 2 ^ 129 := by
  have h : (N.hashes + N.steps + m : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hn
  have p : (0 : ℝ) ≤ N.hashes + N.steps + m := add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have : G.pageCost N m δ ≤ (2 ^ 129) ^ 2 / 2 ^ 512 + 2 ^ 129 * (1 / 2 ^ 260) := by
    rw [pageCost, hd, Nat.cast_pow, Nat.cast_ofNat]
    exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ p h 2)
      (pow_nonneg zero_le_two _)) (mul_le_mul h hδ h₀ (pow_nonneg zero_le_two _))
  refine (mul_le_mul_of_nonneg_left this zero_le_two).trans_lt ?_
  set_option exponentiation.threshold 600 in norm_num

theorem pagedAtSize_of (a : RealizesPaged) (b : RealizesPagedFilled) : PagedAtSize := fun G _ ok X M hX l s r Y near α A N m hN cap => by
  have k : ∀ c ∈ X.used, q ^ 11 ≤ residues (G.ring c).Λ := s.elim (least · r) (least_paired · r)
  have small : bound X { N with hashes := N.hashes + m } (q ^ 11) 1 + 2 * G.pageCost N m (1 / 2 ^ 260) < 1 / 2 ^ 120 + 1 / 2 ^ 129 := by
    refine add_lt_add (s.elim (fun s => wholeBound G X l s (rings_mono hX.rowed r) _ 1 le_rfl cap)
      fun s => whole_paired s (rings_mono hX.rowed r) cap)
      (cost_small G (s.elim (·.digest) (·.digest)) N m ?_ (by positivity) le_rfl)
    have x : N.hashes + m + (2 + (Fintype.card G.H + 1) * parts G.deep) * N.steps ≤ 2 ^ 128 := cap.1
    have y : N.steps ≤ (2 + (Fintype.card G.H + 1) * parts G.deep) * N.steps := Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact ⟨(a G ok X M hX (q ^ 11) 1 (by norm_num) k (.inl rfl) Y _ near α A N m hN).trans_lt small,
    fun fill => (b G ok X M hX (q ^ 11) 1 (by norm_num) k (.inl rfl) fill Y _ near α A N m hN).trans_lt small⟩

end SeedEngine.Proof.Pages
