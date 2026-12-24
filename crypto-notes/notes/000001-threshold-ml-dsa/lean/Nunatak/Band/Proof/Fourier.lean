import Nunatak.Band.Statement.Windows
import Gyre.Band.Proof.Wave
/-! # The Fourier sum of a run: the density, and the bound by moduli -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Common Common.Regularity Common.Regularity.Chars
open scoped BigOperators

/-- The mean over a product of sets of a product of functions of the coordinates. -/
theorem expect_piFinset_prod {ι α : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset α) (g : ι → α → ℂ) :
    𝔼 y ∈ Fintype.piFinset S, ∏ i, g i (y i) = ∏ i, 𝔼 a ∈ S i, g i a := by
  simp only [expect_eq_sum_div_card, Fintype.card_piFinset, ← Finset.prod_univ_sum, prod_div_distrib, Nat.cast_prod]

theorem meanChar_eq (S : Finset Fq) (x : Fq) : meanChar S x = 𝔼 s ∈ S, (ZMod.stdAddChar (x * s) : ℂ) := by
  rw [meanChar, hat, expect_eq_sum_div_card]

theorem norm_meanChar_le (S : Finset Fq) (x : Fq) : ‖meanChar S x‖ ≤ 1 := by
  rw [meanChar, hat, norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos #S with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact zero_le_one
  refine div_le_one_of_le₀ ((norm_sum_le _ _).trans_eq ?_) (Nat.cast_nonneg _)
  simp only [AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one]

theorem char_split (A : Mat) (f : Vec 6 Fq) (c y : Vec 5 Fq) (c' w : Vec 6 Fq) :
    (ZMod.stdAddChar (∑ k, f k * (A.app (c + y) k - (c' + w) k)) : ℂ) =
      ZMod.stdAddChar (∑ k, f k * (A.app c - c') k) * (∏ i, (ZMod.stdAddChar (adj A f i * y i) : ℂ)) *
        ∏ k, (ZMod.stdAddChar (-f k * w k) : ℂ) := by
  rw [← char_sum univ (fun i => adj A f i * y i), ← char_sum univ (fun k => -f k * w k),
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← adj_dot A f y]
  refine congrArg _ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Regularity.app_add, Pi.add_apply, Pi.add_apply, Pi.sub_apply]
  ring

theorem density : Density := by
  intro A Y W c c' hY hW
  have e (y : Vec 5 Fq) (w : Vec 6 Fq) : (if A.app (c + y) = c' + w then (q : ℂ) ^ 1536 else 0) =
      ∑ f : Vec 6 Fq, ZMod.stdAddChar (∑ k, f k * (A.app c - c') k) * (∏ i, (ZMod.stdAddChar (adj A f i * y i) : ℂ)) *
        ∏ k, (ZMod.stdAddChar (-f k * w k) : ℂ) := by
    rw [← Gyre.Band.waveAll A (c + y) (c' + w), Gyre.Band.wave]
    exact sum_congr rfl fun f _ => char_split A f c y c' w
  simp only [e, expect_sum_comm, waveOn]
  refine sum_congr rfl fun f _ => ?_
  simp only [← mul_expect, ← expect_mul]
  rw [expect_piFinset_prod W fun k a => (ZMod.stdAddChar (-f k * a) : ℂ),
    expect_piFinset_prod Y fun i a => (ZMod.stdAddChar (adj A f i * a) : ℂ)]
  simp only [meanChar_eq]
  ring

theorem moduli : Moduli := by
  intro Ω Z T _ r A F D hD
  unfold Run.gap
  refine (Gyre.Band.Core.norm_expect_le _).trans ?_
  rw [← expect_sum_comm]
  refine expect_le_expect fun ω _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hD ω)).trans ((norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_))
  rw [norm_mul, norm_mul, AddChar.norm_apply, one_mul, norm_prod, norm_prod]

end Nunatak.Band
