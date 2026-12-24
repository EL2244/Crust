import Common.Tools.Entropy
/-! # The vector `t` of a stock key under a uniform matrix

If the elements of `s₁` have no common root of `X^256 + 1`, then `A s₁ + s₂` is uniform for a uniform `A`. A stock key has such a
root with chance at most `256/9^5`. -/
noncomputable section
namespace Nunatak.Protocol.RateProof
open Classical Common
open Finset hiding image
open scoped BigOperators ENNReal

theorem expect_add {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) (b : G) : 𝔼 x, f (x + b) = 𝔼 x, f x :=
  Finset.expect_equiv (Equiv.addRight b) (by simp) fun _ _ => rfl

/-- **`t` is uniform** over a uniform matrix, for a key whose part `s₁` vanishes at no root. -/
theorem image_uniform (s : Pair) (h : Slots.zeros (modq s.1) = ∅) (f : Vec 6 Fq → ℝ) :
    (𝔼 A : Mat, f (image A s)) = 𝔼 t, f t := by
  choose B hB using Slots.reach (modq s.1)
  have e (A : Mat) (x : Vec 6 Fq) : image (A + B x) s = x + image A s := by
    have : Mat.app (B x) (modq s.1) = x := funext fun k => hB x k (by rw [h]; exact Nat.zero_le _)
    unfold image
    rw [Slots.add_app, this]
    abel
  calc (𝔼 A : Mat, f (image A s)) = 𝔼 x : Vec 6 Fq, 𝔼 A : Mat, f (image (A + B x) s) :=
        (Finset.expect_const univ_nonempty _).symm.trans
          (Finset.expect_congr rfl fun x _ => (expect_add (fun A : Mat => f (image A s)) (B x)).symm)
    _ = 𝔼 A : Mat, 𝔼 t, f t := by
        rw [Finset.expect_comm]
        exact Finset.expect_congr rfl fun A _ => (Finset.expect_congr rfl fun x _ => by rw [e]).trans (expect_add f _)
    _ = _ := Finset.expect_const univ_nonempty _

theorem digit_residue (c : Fq) : mean (unif (Fin (8 + 1))) (fun a => ind (((-4 + a.val : ℤ) : Fq) = c)) ≤ 1 / 9 := by
  have h := mean_unif_set {a : Fin (8 + 1) | ((-4 + a.val : ℤ) : Fq) = c} 1 (by
    rw [Nat.cast_one, Set.encard_le_one_iff]
    intro a b ha hb
    have e : ((a.val : ℕ) : Fq) = (b.val : ℕ) := by
      have := ha.trans hb.symm
      push_cast at this
      exact add_left_cancel this
    have h1 := a.isLt
    have h2 := b.isLt
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by simp only [q]; omega),
      Nat.mod_eq_of_lt (by simp only [q]; omega)] at e
    exact Fin.ext e)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_fin]
  norm_num

/-- **Few keys vanish at a root.** -/
theorem zeros_rare : mean Stock.key (fun s => ind (Slots.zeros (modq s.1) ≠ ∅)) ≤ 256 / 9 ^ 5 := by
  have one (i : Fin 256) : mean (boxInt 5 (-4) 8) (fun v => ind (i ∈ Slots.zeros (modq v))) ≤ (1 / 9) ^ 5 := by
    have h := Entropy.vanish _ _ digit_residue 0 {i}
    rw [card_singleton, pow_one, ← unif_pi] at h
    rw [boxInt, PMF.monad_map_eq_map, mean_map]
    refine le_trans (mean_mono _ fun v _ => ind_mono fun hv => ?_) h
    rw [singleton_subset_iff, sub_zero]
    exact hv
  have e : mean Stock.key (fun s => ind (Slots.zeros (modq s.1) ≠ ∅)) =
      mean (boxInt 5 (-4) 8) fun v => ind (∃ i ∈ (univ : Finset (Fin 256)), i ∈ Slots.zeros (modq v)) := by
    show mean ((boxInt 5 (-4) 8).bind fun u => (boxInt 6 (-4) 8).bind fun v => PMF.pure (u, v)) _ = _
    simp only [mean_bind, mean_pure, mean_const]
    exact mean_congr _ fun v _ => ind_congr (by
      rw [← nonempty_iff_ne_empty]; exact ⟨fun ⟨i, hi⟩ => ⟨i, mem_univ i, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩)
  rw [e]
  refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => one i).trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, ← ENNReal.inv_pow, div_eq_mul_inv]
  norm_num

theorem expect_toReal {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ≥0∞) (hg : ∀ a, g a ≠ ⊤) :
    𝔼 a, (g a).toReal = (mean (unif α) g).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun a _ => hg a, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card]

/-- **A value in `[0, 1]` that reads `t`**, over a uniform matrix and a stock key, has at most its mean over a uniform `t`, plus the
share of keys that vanish at a root. -/
theorem key_mean_le (f : Vec 6 Fq → ℝ) (f0 : ∀ t, 0 ≤ f t) (f1 : ∀ t, f t ≤ 1) :
    (𝔼 A : Mat, (mean Stock.key fun s => .ofReal (f (image A s))).toReal) ≤ (𝔼 t, f t) + 256 / 9 ^ 5 := by
  have le1 (t) : ENNReal.ofReal (f t) ≤ 1 := ENNReal.ofReal_le_one.2 (f1 t)
  have b0 : 0 ≤ 𝔼 t, f t := Finset.expect_nonneg fun t _ => f0 t
  rw [expect_toReal _ fun A => mean_ne_top _ fun s => le1 _, mean_comm]
  have pt (s : Pair) : (mean (unif Mat) fun A => ENNReal.ofReal (f (image A s))) ≤
      .ofReal (𝔼 t, f t) + ind (Slots.zeros (modq s.1) ≠ ∅) := by
    by_cases h : Slots.zeros (modq s.1) = ∅
    · refine le_add_right (le_of_eq ?_)
      rw [← image_uniform s h f, ← ENNReal.ofReal_toReal (mean_ne_top _ fun A => le1 (image A s)),
        ← expect_toReal _ fun _ => ENNReal.ofReal_ne_top]
      exact congrArg _ (Finset.expect_congr rfl fun A _ => ENNReal.toReal_ofReal (f0 _))
    · rw [ind_pos h]
      exact le_add_left (mean_le_one _ fun A => le1 _)
  have h := (mean_mono Stock.key fun s _ => pt s).trans_eq (mean_add _ _ _)
  rw [mean_const] at h
  have k := toReal_le_add ENNReal.ofReal_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
    (h.trans (add_le_add le_rfl zeros_rare))
  rw [ENNReal.toReal_ofReal b0] at k
  exact k.trans (le_of_eq (by norm_num))
end Nunatak.Protocol.RateProof
