import GyreHelped.Statement.Attempt
import Gyre.Online.Proof.RateCount
import Gyre.Online.Proof.RateFail
/-! # A uniform view seldom passes

Clauses (T2) and (T4) of the test alone bound the chance that a uniform view passes: each coefficient of `ψ` lies
in its window with chance `8377281/q`, and each `v` with chance `8373856/q`, as in Gyre, since the window of (T2) moves with
the constant `261888` and keeps its width. The product is about `0.186`. -/
noncomputable section
namespace GyreHelped
open Classical Finset Function Common
open Gyre.Online (View count_mean_unif_ind card_val_Ico)
open scoped BigOperators ENNReal

/-- An opened low part lies in the window of (T2), whatever the high bits. -/
theorem window_rate (w : ZMod 16) : mean (unif Fq) (fun x => ind (-261683 ≤ (((x.val + w.val) / 16 : ℕ) : ℤ) - 261888 ∧
    (((x.val + w.val) / 16 : ℕ) : ℤ) - 261888 ≤ 261682)) = (8373856 : ℕ) / (q : ℕ) := by
  have hw : w.val < 16 := ZMod.val_lt w
  rw [count_mean_unif_ind, ZMod.card, card_val_Ico (a := 3280 - w.val) (b := 8377136 - w.val) (by unfold q; omega)
    fun _ => by omega, show 8377136 - w.val - (3280 - w.val) = 8373856 by omega]

/-- **Rare.** A uniform view passes the test with chance at most `19/100`. -/
theorem rare : Rare := by
  intro d t cf
  let E (x : Fq) : Prop := 8 * 196 ≤ x.val ∧ x.val < q - 8 * 196
  let F (w : ZMod 16) (x : Fq) : Prop := -261683 ≤ (((x.val + w.val) / 16 : ℕ) : ℤ) - 261888 ∧
    (((x.val + w.val) / 16 : ℕ) : ℤ) - 261888 ≤ 261682
  have h1 : mean (unif (Vec 5 Fq)) (fun p => ind (∀ i, E (p i))) = ((8377281 : ℕ) / (q : ℕ)) ^ 1280 := by
    rw [unif_pi, Gyre.Online.mean_each_all _ fun _ => E]
    simp only [E, Gyre.Online.psi_rate, prod_const, card_univ, Fintype.card_fin]
  have h2 (w : Vec 6 (ZMod 16)) :
      mean (unif (Vec 6 Fq)) (fun p => ind (∀ k, F (w k) (p k))) = ((8373856 : ℕ) / (q : ℕ)) ^ 1536 := by
    rw [unif_pi, Gyre.Online.mean_each_all _ fun k => F (w k)]
    simp only [F, window_rate, prod_const, card_univ, Fintype.card_fin]
  rw [← mean_ind]
  calc mean (unif View) (fun v => ind (Passes d t (cf v) v))
        ≤ mean (unif View) fun v => ind (∀ i, E (v.2.1 i)) * ind (∀ k, F (v.1 k) (v.2.2 k)) :=
        mean_mono _ fun v _ => by rw [← ind_and]; exact ind_mono fun h => ⟨h.2.2.2, h.2.1⟩
    _ = ((8377281 : ℕ) / (q : ℕ)) ^ 1280 * ((8373856 : ℕ) / (q : ℕ)) ^ 1536 := by
      rw [mean_unif_prod]
      refine (congrArg _ (funext fun w => ?_)).trans (mean_const _ _)
      rw [mean_unif_prod]
      simp only [mean_mul, h2, mean_mul_const, h1]
    _ ≤ .ofReal (19 / 100) := by
      rw [Gyre.Online.ofReal_ratio _ _ (by norm_num [q]), Gyre.Online.ofReal_ratio _ _ (by norm_num [q]),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_ofNat] using Gyre.Online.viewRate_le)
    _ = 19 / 100 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

end GyreHelped
