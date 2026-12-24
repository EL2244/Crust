import Common.Ladder.Statement.Further
import Common.Ladder.Proof.Convolve
import Common.Tools.Mean
import Common.Tools.Norm
/-! # Key recovery -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal

/-- The vectors with coefficients of size at most `b`. -/
@[irreducible] def small (n b : ℕ) : Finset (Vec n ℤ) := Fintype.piFinset fun _ => Icc (-b : ℤ) b
theorem card_small (n b : ℕ) : #(small n b) = (2 * b + 1) ^ (n * 256) := by
  rw [small, Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_fin]
  congr 1; omega
theorem mem_small {n b : ℕ} {v : Vec n ℤ} (h : size v ≤ b) : v ∈ small n b := by
  unfold small; exact Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (size_le_iff_abs.1 h i))
theorem few_of {T : Type} [Fintype T] [Nonempty T] (f : Pair → T) (b : ℕ) {c k : ℕ} (hc : Fintype.card T = c)
    (hk : k = 5 * 256 + 6 * 256) : mean (unif T) (fun t => ind (∃ s : Pair, size s.1 ≤ b ∧ size s.2 ≤ b ∧ f s = t)) ≤
    ((2 * b + 1) ^ k : ℕ) * (c : ℝ≥0∞)⁻¹ := by
  have h := mean_ind_mem_le (unif T) (ε := (c : ℝ≥0∞)⁻¹) (fun t => by rw [unif_apply, hc])
    (↑((small 5 b ×ˢ small 6 b).image f)) ((2 * b + 1) ^ k) (by
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact card_image_le.trans_eq (by rw [card_product, card_small, card_small, hk, pow_add]))
  refine (mean_ind_mono _ fun t _ => ?_).trans h
  rintro ⟨s, h1, h2, rfl⟩
  exact mem_coe.2 (mem_image_of_mem f (mem_product.2 ⟨mem_small (n := 5) h1, mem_small (n := 6) h2⟩))
theorem card_vec (n m : ℕ) (h : m = n * 256) : Fintype.card (Vec n Fq) = q ^ m := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, h]
theorem few_preimages (A : Mat) (b : ℕ) : mean (unif (Vec 6 Fq)) (fun t => ind (∃ s : Pair, size s.1 ≤ b ∧ size s.2 ≤ b ∧
    image A s = t)) ≤ ((2 * b + 1) ^ 2816 : ℕ) * ((q ^ 1536 : ℕ) : ℝ≥0∞)⁻¹ := few_of (image A) b (card_vec 6 1536 rfl) rfl
theorem win_le_ind {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (P : α → Prop) (s : σ) :
    win h (p >>= fun a => pure (P a)) s ≤ ind (∃ a, P a) := by
  by_cases e : ∃ a, P a
  · rw [ind_pos e]; exact win_le_one ..
  · rw [win_bind]
    simp only [win_pure, if_neg fun h => e ⟨_, h⟩, mul_zero, tsum_zero, zero_le]
theorem pr_le_of_win {Q : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R Prop} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (e : ∀ s, win E.answer p s ≤ c) : E.Pr p ≤ c.toReal := by
  rw [pr_eq]; exact ENNReal.toReal_mono hc (mean_le E.start fun s _ => e s)
theorem recover_nat : 9 ^ 2816 * 2 ^ 26000 ≤ 8380417 ^ 1536 := by decide +kernel
theorem to_real (b k m : ℕ) : ((((2 * b + 1) ^ k : ℕ) : ℝ≥0∞) * ((q ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal = (2 * b + 1) ^ k / q ^ m := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_pow,
    ← div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
theorem ne_top (b k m : ℕ) : (((2 * b + 1) ^ k : ℕ) : ℝ≥0∞) * ((q ^ m : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (pow_ne_zero _ (by norm_num [q]))))
theorem uniform_finds (W : World) (b : ℕ) (B : Finder W) {c : ℝ≥0∞} (hc : c ≠ ⊤) (few : ∀ A : Mat, mean (unif (Vec 6 Fq))
    (fun t => ind (∃ s : Pair, size s.1 ≤ b ∧ size s.2 ≤ b ∧ image A s = t)) ≤ c) : onUniform W (finds b B) ≤ c.toReal := by
  refine pr_le_of_win W.env hc fun s => ?_
  rw [win_bind]
  refine mean_le (lawWith W.env.answer W.matrix s) fun r _ => ?_
  rw [win_sample_bind]
  exact (mean_mono (unif (Vec 6 Fq)) fun t _ => win_le_ind _ (B r.1 t) _ r.2).trans (few r.1.2)
theorem keyRecovery : KeyRecovery := by
  have hq : (0 : ℝ) < q := by norm_num [q]
  refine ⟨fun W χ b B => ?_, ?_⟩
  · have e : W.mlwe χ (finds b B) = onReal W χ (finds b B) - onUniform W (finds b B) := rfl
    have u := (uniform_finds W b B (ne_top b 2816 1536) (few_preimages · b)).trans_eq (to_real b 2816 1536)
    generalize ((2 * b + 1) ^ 2816 / q ^ 1536 : ℝ) = c at *
    linarith
  · rw [div_le_div_iff₀ (pow_pos hq _) (pow_pos two_pos _), one_mul, show (2 * 4 + 1 : ℝ) = (9 : ℕ) by norm_num]
    have := (Nat.cast_le (α := ℝ)).2 recover_nat
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at this
end Common.Ladder
