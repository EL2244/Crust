import Refine.Pingo.Proof.Shape.Roots
import Refine.Pingo.Proof.Shape.Cos
/-! # The pull and its products stay short -/
noncomputable section
namespace Refine.Pingo
open Finset hiding val
open Real Matrix Common.Negacyclic _root_.Pingo _root_.Pingo.Coin _root_.Pingo.Relation _root_.Pingo.Squares _root_.Pingo.Scores.Proof
open _root_.Pingo.Scores _root_.Pingo.Scores.Fixed
open _root_.Glaze (Elt avg times Checked)
open _root_.Glaze.Proof
namespace Sh

theorem size_mul {a : Elt} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, ‖Glaze.value a j‖ ≤ c) (u : Elt) : size (times a *ᵥ u) ≤ c * size u := by
  refine size_le (mul_nonneg hc (norm_nonneg _)) ?_
  rw [mul_pow, size_sq, ← avg_value_sq, ← avg_value_sq, ← avg_mul]
  refine avg_mono fun j => ?_
  rw [value_times, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h j) 2) (sq_nonneg _)
theorem size_weighed {m : ℕ} {R : Checked m} {a : Elt} {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (h : ∀ j, R.load j * ‖Glaze.value a j‖ ^ 2 ≤ c ^ 2)
    {v : Fin (m * 256) → ℝ} (hv : ∑ i, v i ^ 2 / R.dev i.divNat ^ 2 ≤ s ^ 2) : size (times a *ᵥ (R.matrixᵀ *ᵥ (weigh R *ᵥ v))) ≤ c * s := by
  refine size_le (by positivity) ?_
  have e : avg (fun j => ∑ p, ‖Glaze.value (block v p) j‖ ^ 2 / R.dev p ^ 2) = ∑ i, v i ^ 2 / R.dev i.divNat ^ 2 := by
    rw [sum_blocks, avg, sum_comm, sum_div]
    refine sum_congr rfl fun p _ => ?_
    simp only [(Fixed.divNat_pair p _).1, ← sum_div]
    rw [div_right_comm]; exact congrArg (· / _) (avg_value_sq (block v p))
  rw [← avg_value_sq, mul_pow]
  refine le_trans (avg_mono fun j => ?_) (((avg_mul (c ^ 2) _).trans (congrArg _ e)).trans_le (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
  rw [value_times, norm_mul, mul_pow]
  calc _ ≤ ‖Glaze.value a j‖ ^ 2 * (R.load j * ∑ p, ‖Glaze.value (block v p) j‖ ^ 2 / R.dev p ^ 2) := by gcongr; exact pull_le R v j
    _ = (R.load j * ‖Glaze.value a j‖ ^ 2) * ∑ p, ‖Glaze.value (block v p) j‖ ^ 2 / R.dev p ^ 2 := by ring
    _ ≤ _ := by gcongr; exact h j
theorem le_size {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ size v :=
  abs_le_of_sq_le_sq ((single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq (size_sq v).symm) (norm_nonneg _)
theorem size_sub {n : ℕ} (u v : Fin n → ℝ) : size (u - v) ≤ size u + size v := norm_sub_le (WithLp.toLp 2 u : _root_.Glaze.Vec n) (WithLp.toLp 2 v)

variable {r : Row} {z : Fin 11 → Fin 256 → ℤ} {κ : Fin 128 → ℤ} {K γ : Fin 128 → ℝ}
set_option maxHeartbeats 800000 in
theorem short (hr : r ∈ rows.take 10) (h : Near r z (scaleOf r) κ K γ) (g : Fin 257 → ℤ) (n : Nonce) (hg : ∑ t, g t ^ 2 < 2 ^ 170) (hn : InRange r n)
    (t : Fin 256) : |pulled r (shapeOf r z κ) g n t| < 2 ^ 100 ∧ ∀ j, |spin (z j) (pulled r (shapeOf r z κ) g n) t| < 2 ^ 126 := by
  obtain ⟨D1, -, -, -, -, vle, -, Dσ, cσ⟩ := row_facts r hr
  have hr := List.mem_of_mem_take hr
  have hw := (rowsWide_proof r hr).1
  set D := scaleOf r
  have D0 : 0 < D := by omega
  have Dp : (0 : ℝ) < D := by exact_mod_cast D0
  set x := partAt z D κ
  set R := x.checked r
  have d2 : ∀ p, R.dev p ^ 2 = variance r (decide (5 ≤ p.val)) := fun p => (dev_sq hr x p).trans (variance_cast r p).symm
  have vp : ∀ p, (0 : ℝ) < variance r p := fun p => by exact_mod_cast variance_pos hw p
  set σ : ℝ := 73600000000 / D
  have σ0 : 0 ≤ σ := by positivity
  have hσ : ∀ p, 0 < R.dev p ∧ R.dev p ≤ σ := fun p => by
    have a : 0 ≤ R.dev p := sqrt_nonneg _
    refine ⟨lt_of_le_of_ne a fun e => by have := d2 p; rw [← e] at this; linarith [vp (decide (5 ≤ p.val))], (abs_le_of_sq_le_sq' ?_ σ0).2⟩
    have b : variance r (decide (5 ≤ p.val)) ≤ variance r false := by cases decide (5 ≤ p.val); exacts [le_rfl, vle]
    have c : variance r (decide (5 ≤ p.val)) * D ^ 2 ≤ 73600000000 ^ 2 := by nlinarith [sq_nonneg D]
    rw [d2, div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast c
  have poly : ∀ p, R.poly p = (D : ℝ)⁻¹ • lift (z p) := fun p => funext fun t => div_eq_inv_mul _ _
  set ι' : Elt := (2 ^ 96 : ℝ)⁻¹ • lift (Relation.whole (Scores.inv κ))
  set φ' : Elt := (2 ^ 96 : ℝ)⁻¹ • lift (Relation.whole (phi r D z κ))
  have bi := back_near (a := inverseAt κ) fun k => by
    obtain ⟨-, ⟨a, b⟩, -⟩ := h.ints k
    exact_mod_cast (show |inverseAt κ k| ≤ 2 ^ 120 by rw [abs_le]; constructor <;> omega)
  have bf := back_near (a := phiAt r z D κ) fun k => by
    have := (h.ints k).2.2.2.2
    exact_mod_cast (show |phiAt r z D κ k| ≤ 2 ^ 120 by omega)
  have root : ∀ j : Fin 256, ∃ k : Fin 128, R.load j = γ k ∧ ‖Glaze.value ι' j‖ ≤ 1.001 * K k ∧ ‖Glaze.value φ' j‖ ≤ K k ^ 2 := fun j => by
    obtain ⟨k, h0, h1⟩ := h.root j
    obtain ⟨a1, a2, -⟩ := h.range k
    refine ⟨k, h0, ?_, ?_⟩ <;>
      rw [value_smul, lift_whole, value_whole', h1, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
    · have a := abs_le.1 (bi k); have b := abs_le.1 (h.inverse k)
      simp only [Scores.inv] at a ⊢; norm_num at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
    · have a := abs_le.1 (bf k); have b := abs_le.1 (h.phi k); have c := h.sq k; obtain ⟨s0, s1⟩ := h.share k
      change _ ≤ (2 ^ 96)⁻¹ * val (fun t => (fromRoots (phiAt r z D κ) t / 2 ^ 127 : ℤ)) k ∧
        (2 ^ 96)⁻¹ * val (fun t => (fromRoots (phiAt r z D κ) t / 2 ^ 127 : ℤ)) k ≤ _
      rw [le_div_iff₀ (by norm_num)] at s1
      generalize val (fun t => ((fromRoots (phiAt r z D κ) t / 2 ^ 127 : ℤ) : ℝ)) k = y, K k ^ 2 / (1 + √(1 - γ k * K k ^ 2)) = F at *
      norm_num at a b c s1 ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
  set w : Fin 256 → ℤ := weighed r (shapeOf r z κ) n
  have ew : w = fun t => ∑ p : Bool, (∑ j with decide (5 ≤ j.val) = p,
    spin (adjoint (z j)) (fun e => n (finProdFinEquiv (j, e))) t) * 2 ^ 96 / (D * variance r p) := rfl
  set pull : Fin 256 → ℤ := pulled r (shapeOf r z κ) g n
  have ep : ∀ t, pull t = (spin (Relation.whole (Scores.inv κ)) (fun e => g e.castSucc) t * 2 ^ 16 - spin (Relation.whole (phi r D z κ)) w t) / 2 ^ 112 := fun _ => rfl
  set X := R.matrix
  set ν : Fin (11 * 256) → ℝ := fun j => n j
  set gh : Elt := (2 ^ 80 : ℝ)⁻¹ • lift fun e => g e.castSucc
  set ws : Elt := Xᵀ *ᵥ (weigh R *ᵥ ν)
  set e₂ : Elt := ws - (2 ^ 96 : ℝ)⁻¹ • lift w
  set P : Elt := (2 ^ 80 : ℝ)⁻¹ • lift pull
  set e₁ : Elt := P - (times ι' *ᵥ gh - times φ' *ᵥ ((2 ^ 96 : ℝ)⁻¹ • lift w))
  have tsmul : ∀ (c : ℝ) (a u : Elt), times (c • a) *ᵥ u = c • mul a u := fun c a u => funext fun k => by
    simp only [times, mulVec, dotProduct, mul, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  have msmul : ∀ (c : ℝ) (a u : Elt), mul a (c • u) = c • mul a u := fun c a u => mulVec_smul (times a) c u
  have b1 : size e₁ ≤ 16 * 1 := size_le_of_abs (by positivity) (by norm_num) (by norm_num) fun t => by
    have a := floor_pow (spin (Relation.whole (Scores.inv κ)) (fun e => g e.castSucc) t * 2 ^ 16 - spin (Relation.whole (phi r D z κ)) w t) 112
    have s1 := congrFun (lift_spin (Relation.whole (Scores.inv κ)) fun e => g e.castSucc) t
    have s2 := congrFun (lift_spin (Relation.whole (phi r D z κ)) w) t
    have e : e₁ t = ((pull t : ℝ) - ((spin (Relation.whole (Scores.inv κ)) (fun e => g e.castSucc) t * 2 ^ 16 -
        spin (Relation.whole (phi r D z κ)) w t : ℤ) : ℝ) / 2 ^ 112) / 2 ^ 80 := by
      simp only [e₁, P, ι', φ', gh, tsmul, msmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← s1, ← s2, Int.cast_sub, Int.cast_mul,
        Int.cast_pow, Int.cast_ofNat]
      ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80), div_le_iff₀ (by positivity), ep]
    exact a.trans (by norm_num)
  have b2 : size e₂ ≤ 16 * 2⁻¹ ^ 95 := size_le_of_abs (by positivity) (by norm_num) (by norm_num) fun t => by
    let s (p : Bool) : ℤ := (∑ j with decide (5 ≤ j.val) = p, spin (adjoint (z j)) (fun e => n (finProdFinEquiv (j, e))) t) * 2 ^ 96
    have e1 : ws t = (∑ p, (s p : ℝ) / (D * variance r p : ℤ)) / 2 ^ 96 := by
      simp only [ws, X, transpose_mulVec, Finset.sum_apply, block_weigh]
      rw [← sum_fiberwise univ fun j : Fin 11 => decide (5 ≤ j.val), sum_div]
      refine sum_congr rfl fun p _ => ?_
      simp only [s, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat, sum_mul, sum_div]
      refine sum_congr rfl fun j hj => ?_
      have c : conj (R.poly j) = (D : ℝ)⁻¹ • lift (adjoint (z j)) := funext fun m => by
        simp only [poly, conj, adjoint, Pi.smul_apply, smul_eq_mul, lift]; split_ifs <;> simp
      have l := congrFun (lift_spin (adjoint (z j)) fun e => n (finProdFinEquiv (j, e))) t
      have vp := vp p
      rw [c, tsmul, msmul, d2, (mem_filter.1 hj).2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      refine (congrArg (fun y => (D : ℝ)⁻¹ * ((variance r p : ℝ)⁻¹ * y)) l.symm).trans ?_
      field_simp
    have e : e₂ t = -(∑ p, (((s p / (D * variance r p) : ℤ) : ℝ) - s p / (D * variance r p : ℤ))) / 2 ^ 96 := by
      simp only [e₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1, lift, ew, Int.cast_sum, sum_sub_distrib, s]; ring
    have a : |∑ p, (((s p / (D * variance r p) : ℤ) : ℝ) - s p / (D * variance r p : ℤ))| ≤ 2 :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun p _ =>
        floor_near _ (mul_pos D0 (variance_pos hw p))).trans_eq (by simp))
    rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96), div_le_iff₀ (by positivity)]
    exact a.trans_eq (by norm_num)
  have b4 : size gh ≤ 32 := size_le (by norm_num) (by
    have a : ∑ e : Fin 256, g e.castSucc ^ 2 ≤ 2 ^ 170 := by
      rw [Fin.sum_univ_castSucc (n := 256)] at hg; linarith [sq_nonneg (g (Fin.last 256))]
    have a : ∑ e : Fin 256, (g e.castSucc : ℝ) ^ 2 ≤ 2 ^ 170 := by exact_mod_cast a
    simp only [gh, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, lift]
    norm_num at a ⊢; linarith)
  have b5 : ∑ i, ν i ^ 2 / R.dev i.divNat ^ 2 ≤ 664 ^ 2 := (sum_le_card_nsmul _ _ (625 / 4) fun i _ => by
    have e : decide (5 ≤ i.divNat.val) = decide (5 * 256 ≤ i.val) := by rw [Fin.coe_divNat]; congr 1; exact propext (by omega)
    have a := sq_le_sq' (abs_le.1 (hn i)).1 (abs_le.1 (hn i)).2
    have b := cσ (decide (5 * 256 ≤ i.val))
    have c : 4 * n i ^ 2 ≤ 625 * variance r (decide (5 * 256 ≤ i.val)) := by omega
    have c : 4 * (n i : ℝ) ^ 2 ≤ 625 * variance r (decide (5 * 256 ≤ i.val)) := by exact_mod_cast c
    rw [div_le_iff₀ (pow_pos (hσ _).1 2), d2, e]; simp only [ν]; linarith).trans (by norm_num)
  have split : P = times ι' *ᵥ gh - times φ' *ᵥ ws + (times φ' *ᵥ e₂ + e₁) := by simp only [e₁, e₂, mulVec_sub]; abel
  have facts : ∀ j, ‖Glaze.value ι' j‖ ≤ 1026 ∧ ‖Glaze.value φ' j‖ ≤ 2 ^ 20 ∧ R.load j * ‖Glaze.value ι' j‖ ^ 2 ≤ 1 ^ 2 ∧
      R.load j * ‖Glaze.value φ' j‖ ≤ 1 ∧ R.load j * ‖Glaze.value φ' j‖ ^ 2 ≤ 1024 ^ 2 ∧ R.load j ≤ 1 := fun j => by
    obtain ⟨k, a, b, c⟩ := root j
    obtain ⟨k0, k1, g0, g1, g2⟩ := h.range k
    have q := (h.sq k).2
    have b' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) g0
    have c' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) c 2) g0
    have c'' := mul_le_mul_of_nonneg_left c g0
    have m : γ k * K k ^ 2 * K k ^ 2 ≤ 1 * 2 ^ 20 := mul_le_mul (by linarith) q (sq_nonneg _) zero_le_one
    rw [a]
    refine ⟨by linarith, c.trans q, b'.trans (by rw [mul_pow, mul_left_comm]; linarith), by linarith, c'.trans (by nlinarith), by linarith⟩
  have p1 := size_mul (by norm_num) (fun j => (facts j).1) gh
  have p2 := size_weighed (by norm_num) (by norm_num) (fun j => (facts j).2.2.2.2.1) b5
  have p3 := size_mul (by norm_num) (fun j => (facts j).2.1) e₂
  have q1 := size_times hσ σ0 zero_le_one (fun j => (facts j).2.2.1) gh
  have q2 := size_pull hσ σ0 zero_le_one (by norm_num) (fun j => (facts j).2.2.2.1) b5
  have q3 := size_times hσ σ0 (by norm_num) (fun j => (facts j).2.2.2.2.1) e₂
  have q4 := size_plain hσ σ0 (fun j => (facts j).2.2.2.2.2) e₁
  have s1 : size P < 2 ^ 20 := by
    rw [split]
    refine ((size_add _ _).trans (add_le_add (size_sub _ _) (size_add _ _))).trans_lt ?_
    norm_num at b2 ⊢; linarith
  have s2 : size (X *ᵥ P) ≤ σ * 720 := by
    rw [split, mulVec_add, mulVec_add, mulVec_sub]
    refine ((size_add _ _).trans (add_le_add (size_sub _ _) (size_add _ _))).trans ?_
    have a1 := mul_le_mul_of_nonneg_left b4 σ0
    have a2 := mul_le_mul_of_nonneg_left (show size e₂ ≤ 1 / 1024 from b2.trans (by norm_num)) σ0
    have a3 := mul_le_mul_of_nonneg_left b1 σ0
    linarith
  refine ⟨?_, fun j => ?_⟩
  · have a := (le_size P t).trans_lt s1
    simp only [P, Pi.smul_apply, smul_eq_mul, lift, abs_mul] at a
    exact_mod_cast (show |(pull t : ℝ)| < 2 ^ 100 by norm_num at a ⊢; linarith)
  · have a := (le_size (X *ᵥ P) (finProdFinEquiv (j, t))).trans s2
    have s := congrFun (lift_spin (z j) pull) t
    simp only [X, P, matrix_mulVec, (Fixed.divNat_pair j t).1, (Fixed.divNat_pair j t).2, poly, tsmul, msmul, Pi.smul_apply, smul_eq_mul, ← s, lift,
      abs_mul, abs_inv, abs_of_pos Dp, σ] at a
    rw [inv_mul_le_iff₀ Dp, ← mul_assoc, mul_div_cancel₀ _ Dp.ne'] at a
    exact_mod_cast (show |((spin (z j) pull t : ℤ) : ℝ)| < 2 ^ 126 by norm_num at a ⊢; linarith)
end Sh

end Refine.Pingo
