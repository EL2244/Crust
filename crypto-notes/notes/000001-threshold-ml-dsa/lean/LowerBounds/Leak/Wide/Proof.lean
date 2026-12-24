import LowerBounds.Leak.Wide.Statement
import LowerBounds.Leak.Open.Proof
import LowerBounds.Leak.Proof.Numbers
/-! # The counts for keys of any size: proofs -/
noncomputable section
namespace LowerBounds.Leak.Wide
open Classical Common Open
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball Common.Ball sampleInBall

theorem anyNonce65_holds : AnyNonce65 := by
  intro Q S g St α P st ν y s hg hQ hν hs
  have h := anyNonce 5 49 Q S (2 ^ 19 + 49 * S) g St α P st ν y s hg hν hs
  rw [neg_div, show (((2 ^ 19 + 49 * S : ℕ) : ℝ) + (49 : ℕ) * S + 1) = 2 ^ 19 + 98 * S + 1 by push_cast; ring,
    show (((2 ^ 19 + 49 * S : ℕ) : ℝ) + 2 * (49 : ℕ) * S + 1) = 2 ^ 19 + 147 * S + 1 by push_cast; ring] at h
  refine h.trans (exp_small 12 0.2 64 (by norm_num) (by norm_num) ?_ (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  have h0 : (0 : ℝ) ≤ (2 ^ 19 + 147 * S + 1) ^ 2 := by positivity
  generalize ((2 : ℝ) ^ 19 + 147 * S + 1) ^ 2 = D at hQ h0 ⊢
  push_cast
  linarith

/-- With the attacker's part taken out, the view is the view under the missed part. -/
theorem view_less {α : Type} (A : Mat) (s o : Pair) (y own : α → Pair) (L : List (α × Poly)) :
    (view A (s + o) y own L).map (less o) = view A s y own L := by
  rw [view, view, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp, less, messages, Prod.fst_add, Common.scale_add, modq_add']
  congr 3
  abel

theorem key65_holds : Key65 := by
  intro Q S w σ1 σ2 μ A s o h0 hσ h1 hQ hB hA hs1 hs2
  have e : ∀ L : List ((Pair × Pair) × Poly), recoverWith A (image A (s + o)) o (view A (s + o) Prod.fst Prod.snd L) =
      recover A (image A s) (view A s Prod.fst Prod.snd L) + o := fun L => by
    rw [recoverWith, view_less, Common.image_add, add_sub_cancel_right]
  simp only [e, ne_eq, add_left_inj]
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hw0 : (0 : ℝ) < w := h0.trans_le hσ
  have hN : 2 * ((w : ℝ) + 64) ^ 2 + 2 * (10 * S + 64) ^ 2 ≤ Q := by exact_mod_cast h1
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) h1
  have a1 : (10 + 0.865 : ℝ) ≤ 49 * Q / (8 * w ^ 2 + 16 * 49 * S ^ 2 + 2 * 49 * (11 * w + 49 * S)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hN, hw, hS, sq_nonneg (w : ℝ), sq_nonneg (S : ℝ)]
  have a2 : 57 * (2 * (w : ℝ) ^ 2) ≤ (11 * w + 1) ^ 2 := by nlinarith only [hw, sq_nonneg (w : ℝ)]
  refine closed Q S (11 * w) σ1 σ2 w μ A s h0 (by simpa using hσ) hQ0 hQ hA hs1 hs2 hB ?_ (by push_cast; exact a2)
  rw [bound, neg_div]
  exact exp_small 10 0.865 16 (by norm_num) (by norm_num) (by push_cast; exact a1) (by norm_num)

end LowerBounds.Leak.Wide
