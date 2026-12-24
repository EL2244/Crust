import LowerBounds.Reject.Discrete.Proof.Step
import LowerBounds.Reject.Gauss.Proof.Bound
/-! # The chain over all parties on the integers, and the product of the shares kept -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Set Function Common
open Gauss (Weights level rarity discount level_pos)
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} {M : Model T R n D} {ρ : Fin T → Fin R → ℝ}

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
    (hstep : ∀ j B G, (∀ i, M.Allowed i (B i)) → B j = honest →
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
  obtain ⟨G, herr⟩ := hk j _ hB hj
  rw [max_eq_right h0] at herr
  have h := (hstep j _ G hB hj).trans (add_le_add (mul_le_mul_right hbest _) (mul_le_mul_right herr _))
  have e : P j x = (M.pass (upto j x)).toReal := if_pos ⟨hx, h0⟩
  have hp := (hP j x).1
  have := hρ j
  rw [← ENNReal.ofReal_toReal (fin hB), ← e, ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul hlam,
    ← ENNReal.ofReal_mul (hρ j), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

theorem lifted_le (h : M.PiecesOk) (j : Fin T) (r : Fin R) :
    T * M.lifted j r / M.width r ^ 2 ≤ exp (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2 - 1) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast j.pos
  have h0 := h.1 r
  unfold lifted
  rcases max_cases (M.piece j r ^ 2 + 9) (M.width r ^ 2 / (27 / 8 * T)) with e | e <;> rw [e.1]
  · linarith [add_one_le_exp (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2 - 1)]
  · calc T * (M.width r ^ 2 / (27 / 8 * T)) / M.width r ^ 2 = 8 / 27 := by field_simp
      _ ≤ exp (-1) := by linarith [exp_neg_one_gt_d9]
      _ ≤ _ := exp_le_exp.2 (by
        have : 0 ≤ T * (M.piece j r ^ 2 + 9) / M.width r ^ 2 := by positivity
        linarith)

theorem inverse_le (h : M.PiecesOk) {τ σ lo b₀ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hw : Weights n τ w)
    (hσ : 1 / 2 ≤ σ) (hσ2 : 2 * σ ^ 2 ≤ lo ^ 2) (hlo : 0 < lo) (hW : M.Wide ρ τ σ lo w b₀) (j : Fin T) :
    discount n τ w * T * b₀ ^ 2 * (M.smooth ρ σ).inverse j τ w ≤
      exp (∑ r, w r * (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2 - 1)) := by
  have hd := Gauss.Model.discount_nonneg hτ hw
  have hi := (M.smooth ρ σ).inverse_nonneg j hτ hw
  have hT : (0 : ℝ) < T := by exact_mod_cast j.pos
  have eT : (T : ℝ) = ∏ r, (T : ℝ) ^ w r := by rw [← rpow_sum_of_pos hT, hw.2.1, rpow_one]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW j).2.2 (mul_nonneg hd hT.le)) hi).trans ?_
  conv_lhs => rw [eT]
  rw [discount, Gauss.Model.inverse, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    exp_sum]
  have key : ∀ r, (1 - 2 * τ * w r / n) ^ w r * (T : ℝ) ^ w r *
      (n * τ * (ρ j r ^ 2 - σ ^ 2) / M.width r ^ 2 / w r) ^ w r *
      (w r / ((M.smooth ρ σ).factor j r * (M.smooth ρ σ).pieceVar j r * τ * (n - 2 * τ * w r))) ^ w r =
      (T * M.lifted j r / M.width r ^ 2) ^ w r := fun r => by
    rcases (hw.1 r).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have h1 := sub_pos.2 (hw.2.2 r)
    have hn : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) (hw.2.2 r)
    have h2 := h.1 r
    have h3 := M.lifted_pos j r
    have h4 : 0 < ρ j r ^ 2 - σ ^ 2 := by nlinarith [pow_le_pow_left₀ hlo.le ((hW j).2.1 r) 2]
    have h5 : 1 - 2 * τ * w r / n = (n - 2 * τ * w r) / n := by field_simp
    have h6 : (M.smooth ρ σ).spread j r ^ 2 = ρ j r ^ 2 - σ ^ 2 := sq_sqrt h4.le
    rw [Gauss.Model.factor, smooth_var, h5, h6, ← mul_rpow (by positivity) (by positivity),
      ← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  simp_rw [key]
  refine Finset.prod_le_prod₀ (fun r _ => rpow_nonneg (by have := M.lifted_pos j r; positivity) _) fun r _ => ?_
  rw [mul_comm (w r), exp_mul]
  exact rpow_le_rpow (by have := M.lifted_pos j r; positivity) (lifted_le h j r) (hw.1 r)

theorem prod_kept_le (h : M.PiecesOk) {τ σ lo b₀ K κ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hw : Weights n τ w)
    (hσ : 1 / 2 ≤ σ) (hσ2 : 2 * σ ^ 2 ≤ lo ^ 2) (hlo : 0 < lo) (hW : M.Wide ρ τ σ lo w b₀) (hK : drift (R * n) σ lo < K)
    (hκ : 0 < κ) (hκ2 : κ ≤ 3 / 2)
    (hκb : κ ≤ level K * (1 - drift (R * n) σ lo / K) * √(discount n τ w * T) * b₀) :
    ∏ j, M.kept ρ j τ σ lo K κ w ≤ exp (M.extra τ σ - κ) ^ T := by
  have hK0 : 0 < K := (drift_nonneg _ σ lo).trans_lt hK
  have hβ : 0 < 1 - drift (R * n) σ lo / K := by rw [sub_pos, div_lt_one hK0]; exact hK
  have hL : 0 < level K * (1 - drift (R * n) σ lo / K) := mul_pos (level_pos hK0) hβ
  set L := level K * (1 - drift (R * n) σ lo / K) with hLd
  have hd := Gauss.Model.discount_nonneg hτ hw
  have hi := fun j => (M.smooth ρ σ).inverse_nonneg j hτ hw
  set A := ∑ r, 1 / M.width r ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun r _ => by positivity
  have h1 : (κ / L) ^ 2 ≤ discount n τ w * T * b₀ ^ 2 := by
    rw [← sq_sqrt (show 0 ≤ discount n τ w * T by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rwa [div_le_iff₀ hL, mul_comm, ← mul_assoc]
  have h3 : ∏ j, (κ / L) ^ 2 * (M.smooth ρ σ).inverse j τ w ≤ exp (9 * T ^ 2 * A) := by
    refine (Finset.prod_le_prod₀ (fun j _ => mul_nonneg (sq_nonneg _) (hi j)) fun j _ =>
      (mul_le_mul_of_nonneg_right h1 (hi j)).trans (inverse_le h hτ hw hσ hσ2 hlo hW j)).trans ?_
    rw [← exp_sum, exp_le_exp, Finset.sum_comm, hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have h0 := h.1 r
    have hw1 : w r ≤ 1 := hw.2.1 ▸ Finset.single_le_sum (fun r _ => hw.1 r) (Finset.mem_univ r)
    have h2 : (∑ j, M.piece j r ^ 2) / M.width r ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (h.2.2 r)
    have e : ∑ j : Fin T, (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2 - 1) =
        T * ((∑ j, M.piece j r ^ 2) / M.width r ^ 2 - 1) + 9 * T ^ 2 * (1 / M.width r ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← Finset.mul_sum, e]
    have h4 : (T : ℝ) * ((∑ j, M.piece j r ^ 2) / M.width r ^ 2 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg T) (by linarith)
    have h5 : 0 ≤ 9 * (T : ℝ) ^ 2 * (1 / M.width r ^ 2) := by positivity
    nlinarith [hw.1 r, mul_nonneg (hw.1 r) (neg_nonneg.2 h4), mul_le_of_le_one_left h5 hw1]
  have h4 : ∀ j, M.kept ρ j τ σ lo K κ w = exp (T * (1.7 * n * τ * σ ^ 2) * A + R * n / 2 ^ 112 - κ) *
      ((κ / L) ^ 2 * (M.smooth ρ σ).inverse j τ w) ^ (κ / 2) := fun j => by
    rw [kept, mul_rpow (sq_nonneg _) (hi j), ← rpow_natCast (κ / L), ← rpow_mul (by positivity), ← hLd, ← hA,
      exp_sub, exp_neg, show ((2 : ℕ) : ℝ) * (κ / 2) = κ by push_cast; ring]
    ring
  simp_rw [h4]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.finsetProd_rpow _ _ fun j _ => mul_nonneg (sq_nonneg _) (hi j)]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (Finset.prod_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hi j)) h3
    (by positivity)) (by positivity)).trans ?_
  rw [← exp_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp, extra, ← hA]
  have : 0 ≤ (T : ℝ) ^ 2 * A := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hκ2 this]

end Model

theorem lowerBound_holds : LowerBound := by
  intro T R n D M ρ τ σ lo ε b₀ K κ w ht h hτ hc hw hlo hW hε hk hσ hσ2 hwid hK hx hκ0 hκ2 hκb
  set x := gain ε K (R * n) σ with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hx1 : 0 < 1 - x := sub_pos.2 hx
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine (Model.pass_le_one ht M.allowed_honest).trans (ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_))
    have : 1 ≤ exp (M.extra τ σ - 0) := one_le_exp (by rw [sub_zero]; unfold Model.extra; positivity)
    rw [one_le_div (by positivity)]; nlinarith
  have hK0 : 0 < K := (Model.drift_nonneg _ σ lo).trans_lt hK
  have hβ : 0 < 1 - drift (R * n) σ lo / K := by rw [sub_pos, div_lt_one hK0]; exact hK
  have hL := level_pos hK0
  have hη : 0 < x / (1 - x) := by positivity
  have hkept : ∀ j, 0 ≤ M.kept ρ j τ σ lo K κ w := fun j => by
    have := (M.smooth ρ σ).inverse_nonneg j hτ hw
    unfold Model.kept; positivity
  have hl : (1 + 1 / (x / (1 - x))) * (1 + √(rarity K * blur (R * n) σ)) ^ 2 * ε = x := by
    have : (1 + √(rarity K * blur (R * n) σ)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [mul_assoc, this]; field_simp; ring
  have main := Model.pass_le_prod ht (ρ := fun j => (1 + x / (1 - x)) * M.kept ρ j τ σ lo K κ w)
    (fun j => mul_nonneg (by positivity) (hkept j)) (by positivity) hε.le (hl.trans_lt hx) hk
    fun j B G hB hj => Model.step j h
      (M.one_party ρ j h hτ hc hw hσ hσ2 hlo (hW j).1 (hW j).2.1 hwid hK hκ hκ2 hη) hB hj G
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : ∀ j, (1 + x / (1 - x)) * M.kept ρ j τ σ lo K κ w / (1 - x) = M.kept ρ j τ σ lo K κ w / (1 - x) ^ 2 :=
    fun j => by field_simp; ring
  simp_rw [hl, e]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
  exact div_le_div_of_nonneg_right (Model.prod_kept_le h hτ hw hσ hσ2 hlo hW hK hκ hκ2 hκb) (by positivity)

end LowerBounds.Reject.Discrete
