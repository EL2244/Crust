import LowerBounds.Reject.Gauss.Proof.Step
import LowerBounds.Reject.Proof.Chain
/-! # The chain over all parties, and the product of the shares kept

The parties turn corrupt one after another, each redrawing its state to raise the chance of a pass. The bounds for
one party multiply. Each is a product of powers of the party's shares of the nonce's variance, so the inequality of
means shows that no split of the variance does better than the equal one. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Set Function Common
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} {M : Model T R n D}

/-- The play in which the first `k` parties follow `x` and the others are honest. -/
def upto (k : ℕ) (x : Fin T → Strategy R n D) : Fin T → Strategy R n D := fun i => if i.val < k then x i else honest

theorem upto_succ (j : Fin T) (x : Fin T → Strategy R n D) (y : Strategy R n D) :
    upto (j + 1) (update x j y) = update (upto j x) j y := by
  funext i
  by_cases h : i = j
  · subst h; simp [upto]
  · have : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp only [upto, update_of_ne h, show i.val < j.val + 1 ↔ i.val < j.val by omega]

namespace Model

theorem allowed_upto {x : Fin T → Strategy R n D} (hx : ∀ i, M.Allowed i (x i)) (k : ℕ) (i : Fin T) :
    M.Allowed i (upto k x i) := by
  unfold upto; split_ifs
  exacts [hx i, M.allowed_honest i]

theorem allowed_update {x : Fin T → Strategy R n D} (hx : ∀ i, M.Allowed i (x i)) {j : Fin T} {y : Strategy R n D}
    (hy : M.Allowed j y) (i : Fin T) : M.Allowed i (update x j y i) := by
  by_cases h : i = j
  · subst h; rwa [update_self]
  · rw [update_of_ne h]; exact hx i

/-- Bounds for one party, with an error, multiply along the chain. -/
theorem pass_le_prod (ht : M.TestOk) {ρ : Fin T → ℝ} {lam ε : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (hlt : lam * ε < 1) (hk : M.KeyFree ε)
    (hstep : ∀ j B G, (∀ i, M.Allowed i (B i)) → B j = honest → (∀ d, Measurable (G d)) →
      M.pass B ≤ ENNReal.ofReal (ρ j) * mean M.data (M.best B j) + ENNReal.ofReal lam * M.simError j B G) :
    M.passHonest ≤ ENNReal.ofReal (∏ j, ρ j / (1 - lam * ε)) := by
  classical
  let P : ℕ → (Fin T → Strategy R n D) → ℝ := fun k x =>
    if (∀ i, M.Allowed i (x i)) ∧ M.passHonest ≤ M.pass (upto k x) then (M.pass (upto k x)).toReal else 0
  have hP : ∀ k x, 0 ≤ P k x ∧ P k x ≤ 1 := fun k x => by
    simp only [P]; split_ifs with h
    · exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using pass_le_one ht (allowed_upto h.1 k))⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have fin : ∀ {B}, (∀ i, M.Allowed i (B i)) → M.pass B ≠ ∞ := fun hB =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (pass_le_one ht hB)
  have main := chain_holds T (Strategy R n D) (fun j => {y | M.Allowed j y}) P ρ (fun j x => ε * P j x) lam ε
    (fun j => ⟨honest, M.allowed_honest j⟩) hP hρ hlam hlt ?_ (fun _ _ _ => le_rfl) (fun _ => honest)
    M.allowed_honest
  · have e : upto 0 (fun _ : Fin T => (honest : Strategy R n D)) = fun _ => honest := by funext i; simp [upto]
    simp only [P, e] at main
    rw [if_pos ⟨M.allowed_honest, le_rfl⟩] at main
    rw [passHonest, ← ENNReal.ofReal_toReal (fin M.allowed_honest)]
    exact ENNReal.ofReal_le_ofReal main
  intro j x hx
  set S := ⨆ y : {y | M.Allowed j y}, P (j + 1) (update x j y)
  have hS : 0 ≤ S := Real.iSup_nonneg fun y => (hP _ _).1
  by_cases h0 : M.passHonest ≤ M.pass (upto j x)
  swap
  · have : P j x = 0 := if_neg fun h => h0 h.2
    rw [this]; have := hρ j; positivity
  have hB := allowed_upto (M := M) hx j
  have hj : upto j x j = honest := by simp [upto]
  have key : ∀ y, M.Allowed j y → M.passHonest ≤ M.pass (update (upto j x) j y) →
      M.pass (update (upto j x) j y) ≤ ENNReal.ofReal S := fun y hy h => by
    have h1 : P (j + 1) (update x j y) ≤ S :=
      le_ciSup (f := fun y : {y | M.Allowed j y} => P (j + 1) (update x j y))
        ⟨1, by rintro _ ⟨y, rfl⟩; exact (hP _ _).2⟩ ⟨y, hy⟩
    simp only [P, upto_succ] at h1
    rw [if_pos ⟨allowed_update hx hy, h⟩] at h1
    rw [← ENNReal.ofReal_toReal (fin (allowed_update hB hy))]
    exact ENNReal.ofReal_le_ofReal h1
  have hbest : mean M.data (M.best (upto j x) j) ≤ ENNReal.ofReal S := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    obtain ⟨y, hy, h⟩ := reach_best j ht hB (δ := δ) (by exact_mod_cast hδ.ne')
    refine h.trans (add_le_add_left ?_ _)
    rcases le_total M.passHonest (M.pass (update (upto j x) j y)) with h1 | h1
    · exact key y hy h1
    · have := key honest (M.allowed_honest j) (by rwa [← hj, update_eq_self])
      rw [← hj, update_eq_self] at this
      exact h1.trans (h0.trans this)
  obtain ⟨G, hG, herr⟩ := hk j _ hB hj
  rw [max_eq_right h0] at herr
  have h := (hstep j _ G hB hj hG).trans (add_le_add (mul_le_mul_right hbest _) (mul_le_mul_right herr _))
  have e : P j x = (M.pass (upto j x)).toReal := if_pos ⟨hx, h0⟩
  have hp := (hP j x).1
  have := hρ j
  rw [← ENNReal.ofReal_toReal (fin hB), ← e, ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul hlam,
    ← ENNReal.ofReal_mul (hρ j), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

theorem spread_ne {τ b₀ : ℝ} {w : Fin R → ℝ} (hb : b₀ ≠ 0) (hW : M.Wide τ w b₀) (j : Fin T) (r : Fin R)
    (hr : 0 < w r) : M.spread j r ≠ 0 := fun h0 => by
  have := hW j
  rw [Finset.prod_eq_zero (Finset.mem_univ r) (by rw [h0]; simp [zero_rpow hr.ne'])] at this
  exact absurd this (not_le.2 (sq_pos_of_ne_zero hb))

theorem discount_nonneg {τ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hw : Weights n τ w) : 0 ≤ discount n τ w :=
  Finset.prod_nonneg fun r _ => rpow_nonneg (by
    have h1 := hw.2.2 r
    have h2 : 0 ≤ 2 * τ * w r := by have := hw.1 r; positivity
    rw [sub_nonneg, div_le_one (h2.trans_lt h1)]; exact h1.le) _

theorem inverse_le (h : M.PiecesOk) {τ b₀ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hw : Weights n τ w) (hb : b₀ ≠ 0)
    (hW : M.Wide τ w b₀) (j : Fin T) : discount n τ w * b₀ ^ 2 * M.inverse j τ w ≤ ∑ r, w r * M.share j r := by
  have hd := discount_nonneg hτ hw
  have hi := M.inverse_nonneg j hτ hw
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW j) hd) hi).trans ?_
  refine le_trans (le_of_eq ?_) (Real.geom_mean_le_arith_mean_weighted Finset.univ w (M.share j)
    (fun r _ => hw.1 r) hw.2.1 fun r _ => (h.2.1 j r).le)
  rw [discount, inverse, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rcases (hw.1 r).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have h1 := sub_pos.2 (hw.2.2 r)
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) (hw.2.2 r)
  have h2 := h.1 r
  have h3 := h.2.1 j r
  have h4 := spread_ne hb hW j r h0
  have h5 : 1 - 2 * τ * w r / n = (n - 2 * τ * w r) / n := by field_simp
  rw [factor, M.coe_pieceVar j h, h5, ← mul_rpow (by positivity) (by positivity),
    ← mul_rpow (by positivity) (by positivity)]
  congr 1; field_simp

theorem prod_kept_le (h : M.PiecesOk) {τ b₀ K κ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hw : Weights n τ w)
    (hW : M.Wide τ w b₀) (hK : 0 < K) (hκ : 0 < κ) (hκb : κ ≤ level K * √(discount n τ w * T) * b₀) :
    ∏ j, M.kept j τ K κ w ≤ exp (-κ) ^ T := by
  have hL := level_pos hK
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  have hd := discount_nonneg hτ hw
  have hi := fun j => M.inverse_nonneg j hτ hw
  have h1 : (κ / level K) ^ 2 ≤ discount n τ w * T * b₀ ^ 2 := by
    rw [← sq_sqrt (show 0 ≤ discount n τ w * T by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rwa [div_le_iff₀ hL, mul_comm, ← mul_assoc]
  have h2 : ∀ j, (κ / level K) ^ 2 * M.inverse j τ w ≤ exp (T * (∑ r, w r * M.share j r) - 1) := fun j => by
    refine le_trans ?_ (add_one_le_exp _)
    have := mul_le_mul_of_nonneg_left (inverse_le h hτ hw hb hW j) (Nat.cast_nonneg (α := ℝ) T)
    nlinarith [mul_le_mul_of_nonneg_right h1 (hi j)]
  have h3 : ∏ j, (κ / level K) ^ 2 * M.inverse j τ w ≤ 1 := by
    refine (Finset.prod_le_prod₀ (fun j _ => mul_nonneg (sq_nonneg _) (hi j)) fun j _ => h2 j).trans ?_
    rw [← exp_sum, exp_le_one_iff, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have : ∑ r, ∑ j, w r * M.share j r ≤ 1 := by
      rw [← hw.2.1]
      exact Finset.sum_le_sum fun r _ => by
        rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hw.1 r) (h.2.2 r)
    have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) T) this
    simpa using this
  have h4 : ∀ j, M.kept j τ K κ w = exp (-κ) * ((κ / level K) ^ 2 * M.inverse j τ w) ^ (κ / 2) := fun j => by
    rw [kept, mul_rpow (sq_nonneg _) (hi j), ← rpow_natCast, ← rpow_mul (by positivity), mul_assoc]
    congr 3; push_cast; ring
  simp_rw [h4]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.finsetProd_rpow _ _ fun j _ => mul_nonneg (sq_nonneg _) (hi j)]
  exact mul_le_of_le_one_right (by positivity)
    (rpow_le_one (Finset.prod_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hi j)) h3 (by positivity))

end Model

theorem lowerBound_holds : LowerBound := by
  intro T R n D M τ ε b₀ K κ w ht h hτ hc hw hW hε hk hK hx hκ0 hκ2 hκb
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hx1 : 0 < 1 - x := sub_pos.2 hx
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine (Model.pass_le_one ht M.allowed_honest).trans (ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_))
    rw [neg_zero, exp_zero, one_le_div (by positivity)]; nlinarith
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  have hL := level_pos hK
  have hη : 0 < x / (1 - x) := by positivity
  have hkept : ∀ j, 0 ≤ M.kept j τ K κ w := fun j => by
    have := M.inverse_nonneg j hτ hw
    unfold Model.kept; positivity
  have hl : (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 * ε = x := by
    have : (1 + √(rarity K)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [mul_assoc, this]; field_simp; ring
  have main := Model.pass_le_prod ht (ρ := fun j => (1 + x / (1 - x)) * M.kept j τ K κ w)
    (fun j => mul_nonneg (by positivity) (hkept j)) (by positivity) hε.le (hl.trans_lt hx) hk
    fun j B G hB hj hG => Model.step j ht h hτ hc hw (Model.spread_ne hb hW j) hK hκ hκ2 hη hB hj hG
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : ∀ j, (1 + x / (1 - x)) * M.kept j τ K κ w / (1 - x) = M.kept j τ K κ w / (1 - x) ^ 2 := fun j => by
    field_simp; ring
  simp_rw [hl, e]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
  exact div_le_div_of_nonneg_right (Model.prod_kept_le h hτ hw hW hK hκ hκb) (by positivity)

end LowerBounds.Reject.Gauss
