import Glaze.Finer.Game.Proof.Fixed.CentreKey
-- A copy of `Glaze.Game.Proof.Fixed.Centre` for cells of 11 bits and more signers.
/-! # The map `M` and the centres of the printed program -/
noncomputable section
namespace Glaze.Game.Fixed
open Finset Real Matrix Common.Negacyclic Glaze.Proof Pingo.Scores.Fixed Centre
open Common (Pair)
open JointTest (polyMul conjugate)

namespace Centre
variable {ρ : Row} {x : Pair} {κ : Fin 128 → ℤ}
/-- An integer element times a real number. -/
def scaled (c : ℝ) (a : Fin 256 → ℤ) : Elt := fun k => c * a k

theorem times_scaled (c d : ℝ) (a b : Fin 256 → ℤ) (k : Fin 256) : (times (scaled c a) *ᵥ scaled d b) k = c * d * (mul a b k : ℤ) := by
  simp only [times, mulVec, dotProduct, mul, scaled, Int.cast_sum, mul_sum]
  exact sum_congr rfl fun e _ => by split_ifs <;> push_cast <;> ring

theorem times_sub (a b : Elt) : times (a - b) = times a - times b := by
  ext k e; simp only [times, Pi.sub_apply, Matrix.sub_apply]; split_ifs <;> ring

theorem poly_eq (p : Fin 11) : (ρ.checked x κ).poly p = scaled (ρ.D : ℝ)⁻¹ (Spec.poly (Spec.flat x) p) := funext fun k => by
  have e : (finProdFinEquiv (p, k)).val = k + 256 * p := rfl
  refine (congrArg (fun z : ℤ => (z : ℝ) / ρ.D) ?_).trans (div_eq_inv_mul ..)
  rw [Spec.poly, Spec.flat]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · exact congrArg x.2 (Fin.ext (show k + 256 * (p.val - 5) = (finProdFinEquiv (p, k)).val - 5 * 256 by omega))

theorem dev_eq (h : ρ ∈ rows) (p : Fin 11) : (ρ.checked x κ).dev p ^ 2 =
    (Spec.variance ρ (decide (5 ≤ p.val))).1 / (Spec.variance ρ (decide (5 ≤ p.val))).2 := by
  obtain ⟨T, v1, v2, -⟩ := rows_var ρ h
  obtain ⟨e1, e2, -⟩ := Prem.dev_sq h
  have T : (0 : ℝ) < ρ.T' := by exact_mod_cast T
  by_cases c : p.val < 5
  · rw [decide_eq_false (by omega), show (ρ.checked x κ).dev p = _ from if_pos c, e1, Row.dev, Spec.variance,
      sq_sqrt (by positivity), Nat.cast_sub v1.le]
    push_cast; field_simp; ring
  · have v3 : (ρ.T' : ℝ) * 4092 ^ 2 ≤ 12 * ρ.dev₂ ^ 2 := by exact_mod_cast (Nat.le_add_right ..).trans v2.le
    rw [decide_eq_true (by omega), show (ρ.checked x κ).dev p = _ from if_neg c, e2, Row.dev, Spec.variance,
      sq_sqrt (div_nonneg (sub_nonneg.2 v3) (by positivity)), Nat.sub_sub, Nat.cast_sub v2.le]
    push_cast; field_simp; ring

theorem variance_pos (h : ρ ∈ rows) (b : Bool) : 0 < (Spec.variance ρ b).1 ∧ 0 < (Spec.variance ρ b).2 := by
  obtain ⟨T, v1, v2, -⟩ := rows_var ρ h
  cases b <;> simp only [Spec.variance] <;> omega

theorem dev_mem (h : ρ ∈ rows) : ∃ V : ℝ, 0 < V ∧ ∀ p, V ≤ (ρ.checked x κ).dev p ^ 2 ∧ (ρ.checked x κ).dev p ^ 2 ≤ 6.2 ^ 2 * V ∧
    (ρ.checked x κ).dev p ≤ 53666 := by
  obtain ⟨T, -, -, -, -, v1, v2, v3, -⟩ := rows_var ρ h
  have p2 := (variance_pos h true).1
  have T : (0 : ℝ) < ρ.T' := by exact_mod_cast T
  have a : ∀ p : Fin 11, (ρ.checked x κ).dev p ^ 2 * ρ.T' = (Spec.variance ρ false).1 ∨
      (ρ.checked x κ).dev p ^ 2 * ρ.T' = (Spec.variance ρ true).1 / 12 := fun p => by
    rw [dev_eq h]
    cases decide (5 ≤ p.val)
    · exact .inl (div_mul_cancel₀ _ T.ne')
    · exact .inr (by rw [show (Spec.variance ρ true).2 = 12 * ρ.T' from rfl]; push_cast; field_simp)
  generalize (Spec.variance ρ false).1 = A, (Spec.variance ρ true).1 = B at *
  have p2 : (0 : ℝ) < B := by exact_mod_cast p2
  have v1 : (A : ℝ) ≤ 53666 ^ 2 * ρ.T' := by exact_mod_cast v1
  have v2 : (B : ℝ) ≤ 12 * A := by exact_mod_cast v2
  have v3 : 1200 * (A : ℝ) ≤ 3844 * B := by exact_mod_cast v3
  refine ⟨B / 12 / ρ.T', by positivity, fun p => ⟨?_, ?_, (abs_le_of_sq_le_sq' (le_of_mul_le_mul_right ?_ T) (by norm_num)).2⟩⟩
  · rw [div_le_iff₀ T]; rcases a p with e | e <;> linarith
  · rw [← mul_div_assoc, le_div_iff₀ T]; rcases a p with e | e <;> linarith
  · rcases a p with e | e <;> linarith

/-- The value `w` of the program. -/
def weighed (ρ : Row) (x : Pair) (n : Nonce) (t : Fin 256) : ℤ := ∑ b : Bool, ((∑ p ∈ univ.filter fun p : Fin 11 => decide (5 ≤ p.val) = b,
  polyMul (conjugate (Spec.poly (Spec.flat x) p)) (Spec.poly n p) t) * ((Spec.variance ρ b).2 * 2 ^ 96)).tdiv ((Spec.variance ρ b).1 * ρ.D)

theorem weighed_near (h : ρ ∈ rows) (n : Nonce) (t : Fin 256) :
    |((ρ.checked x κ).matrixᵀ *ᵥ (weigh (ρ.checked x κ) *ᵥ fun j => (n j : ℝ)) - scaled (2 ^ 96)⁻¹ (weighed ρ x n)) t| ≤ 2⁻¹ ^ 95 := by
  obtain ⟨-, -, -, D0, -⟩ := rows_var ρ h
  let s (b : Bool) : ℤ := (∑ p ∈ univ.filter fun p : Fin 11 => decide (5 ≤ p.val) = b,
    polyMul (conjugate (Spec.poly (Spec.flat x) p)) (Spec.poly n p) t) * ((Spec.variance ρ b).2 * 2 ^ 96)
  let d (b : Bool) : ℤ := (Spec.variance ρ b).1 * ρ.D
  have e : ((ρ.checked x κ).matrixᵀ *ᵥ (weigh (ρ.checked x κ) *ᵥ fun j => (n j : ℝ))) t = (∑ b, (s b : ℝ) / d b) / 2 ^ 96 := by
    simp only [transpose_mulVec, Finset.sum_apply, block_weigh]
    rw [← sum_fiberwise univ fun p : Fin 11 => decide (5 ≤ p.val), sum_div]
    refine sum_congr rfl fun b _ => ?_
    simp only [s, d, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, sum_mul, sum_div]
    refine sum_congr rfl fun p hp => ?_
    have c : conj ((ρ.checked x κ).poly p) = scaled (ρ.D : ℝ)⁻¹ (conjugate (Spec.poly (Spec.flat x) p)) := funext fun m => by
      simp only [poly_eq, conj, conjugate, scaled]; split_ifs <;> simp
    rw [c, dev_eq h, (mem_filter.1 hp).2]
    refine (times_scaled _ _ _ (Spec.poly n p) t).trans ?_
    rw [show polyMul (conjugate (Spec.poly (Spec.flat x) p)) (Spec.poly n p) t = mul _ _ t from rfl]
    field_simp
  have a : |∑ b, (((s b).tdiv (d b) : ℝ) - s b / d b)| ≤ 2 := (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun b _ =>
    cut_near _ _ (by have := (variance_pos h b).1; positivity)).trans_eq (by simp))
  rw [sum_sub_distrib, ← Int.cast_sum, abs_le] at a
  rw [Pi.sub_apply, e, scaled, show weighed ρ x n t = ∑ b, (s b).tdiv (d b) from rfl, abs_le]
  constructor <;> linarith [a.1, a.2]

theorem shift_near (a g b w : Fin 256 → ℤ) {D : ℝ} (D0 : 0 ≤ D) (D1 : D ≤ 2520) (t : Fin 256) :
    |(scaled (D / 2 ^ 80) (fun t => Spec.nearestUp (Spec.wide a (fun e => g e * 2 ^ 16) t - Spec.wide b w t) 16) -
      (times (scaled (D / 2 ^ 96) a) *ᵥ scaled (2 ^ 80)⁻¹ g - times (scaled (D / 2 ^ 96) b) *ᵥ scaled (2 ^ 96)⁻¹ w)) t| ≤ 2520 * (0.504 * 2⁻¹ ^ 80) := by
  have e : scaled (2 ^ 80)⁻¹ g = scaled (2 ^ 96)⁻¹ fun e => g e * 2 ^ 16 := funext fun e => by
    simp only [scaled]; push_cast; ring
  have h1 := abs_le.1 (wide_near a (fun e => g e * 2 ^ 16) t)
  have h2 := abs_le.1 (wide_near b w t)
  have h3 := abs_le.1 (up_near (Spec.wide a (fun e => g e * 2 ^ 16) t - Spec.wide b w t) 15)
  rw [e, Pi.sub_apply, Pi.sub_apply, times_scaled, times_scaled, Common.Negacyclic.mul_comm' a,
    Common.Negacyclic.mul_comm' b, scaled]
  rw [Int.cast_sub, show 15 + 1 = 16 from rfl] at h3
  generalize (Spec.nearestUp _ _ : ℝ) = u, (Spec.wide a _ t : ℝ) = A, (Spec.wide b w t : ℝ) = B, ((mul _ a t : ℤ) : ℝ) = A',
    ((mul w b t : ℤ) : ℝ) = B' at *
  rw [show D / 2 ^ 80 * u - (D / 2 ^ 96 * (2 ^ 96)⁻¹ * A' - D / 2 ^ 96 * (2 ^ 96)⁻¹ * B') = D * (u / 2 ^ 80 - (A' - B') / 2 ^ 192) by ring,
    abs_mul, abs_of_nonneg D0]
  exact mul_le_mul D1 (abs_le.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩) (abs_nonneg _) (by norm_num)

theorem size_head (y : Vec 257) : size (fun e : Fin 256 => y e.castSucc) ≤ ‖y‖ := size_le (norm_nonneg y) (by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc (n := 256)]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (y (Fin.last 256))])
end Centre

theorem centreProgram : CentreProgram := by
  intro ρ hρ σ sharp x κ pass
  obtain ⟨-, -, -, D0, D1, -⟩ := rows_var ρ hρ
  have D0 : (0 : ℝ) < ρ.D := by exact_mod_cast D0
  have D1 : (ρ.D : ℝ) ≤ 2520 := by exact_mod_cast D1
  have range := Prem.inRange (x := x) (κ := κ) hρ
  obtain ⟨ι, φ, sι, sφ, exact⟩ := roots range pass.2 (len_mem hρ).2
  obtain ⟨V, V0, hV⟩ := dev_mem (x := x) (κ := κ) hρ
  have key := sharp.key x κ pass
  have poly := poly_eq (ρ := ρ) (x := x) (κ := κ)
  have near := weighed_near (x := x) (κ := κ) hρ
  set K := ρ.checked x κ
  have hσ : ∀ p, 0 < K.dev p ∧ K.dev p ≤ 53666 := fun p => ⟨range.1 p, (hV p).2.2⟩
  set ι' := scaled (ρ.D / 2 ^ 96) (σ.inverse x κ)
  set φ' := scaled (ρ.D / 2 ^ 96) (σ.phi x κ)
  -- the values at one root
  have root : ∀ j, ∃ k m : ℝ, 2⁻¹ ^ 10 ≤ k ∧ k ≤ 0.27 ∧ K.load j ≤ k ^ 2 ∧ k ^ 2 ≤ m ∧ value K.kappa j = k ∧ value ι j = (k⁻¹ : ℝ) ∧
      value φ j = (m⁻¹ : ℝ) ∧ 2 * m⁻¹ - m⁻¹ * K.load j * m⁻¹ = k⁻¹ * k⁻¹ ∧ k * ‖value (ι' - ι) j‖ ≤ 2⁻¹ ^ 77 ∧
      m * ‖value (φ - φ') j‖ ≤ 2⁻¹ ^ 65 := fun j => by
    obtain ⟨k, e, k0, k1, l, a, b⟩ := exact j
    have kp : 0 < k := lt_of_lt_of_le (by positivity) k0
    obtain ⟨c, d⟩ := key j
    rw [e, Complex.ofReal_re] at c d
    have s := sq_sqrt (sub_nonneg.2 ((div_le_one (pow_pos kp 2)).2 l))
    have s0 := sqrt_nonneg (1 - K.load j / k ^ 2)
    generalize √(1 - K.load j / k ^ 2) = y at *
    have mp : 0 < k ^ 2 * (1 + y) := by positivity
    have rel : ∀ (m : ℝ) (a : Elt) (z : Fin 256 → ℤ), 0 < m → value a j = (m⁻¹ : ℝ) → m * ‖value (scaled (ρ.D / 2 ^ 96) z - a) j‖ =
        ‖m * value (fun t => ρ.D * z t / 2 ^ 96) j - 1‖ := fun m a z m0 h => by
      rw [show (1 : ℂ) = m * value a j by rw [h, ← Complex.ofReal_mul, mul_inv_cancel₀ m0.ne', Complex.ofReal_one], ← mul_sub,
        ← value_sub, norm_mul, Complex.norm_of_nonneg m0.le,
        show scaled (ρ.D / 2 ^ 96) z = fun t => (ρ.D * z t / 2 ^ 96 : ℝ) from funext fun t => div_mul_eq_mul_div ..]
    refine ⟨k, _, k0, k1, l, le_mul_of_one_le_right (sq_nonneg _) (by linarith), e, a, b, ?_, (rel _ _ _ kp a).trans_le c, ?_⟩
    · rw [show K.load j = k ^ 2 * (1 - y ^ 2) by rw [s]; field_simp; ring]; field_simp; ring
    · rw [value_sub, norm_sub_rev, ← value_sub]; exact (rel _ _ _ mp b).trans_le d
  have inverse : (times K.kappa)⁻¹ = times ι := Matrix.inv_eq_left_inv (matrix_ext fun u j => by
    obtain ⟨k, -, k0, -, -, -, a, b, -⟩ := root j
    rw [← mulVec_mulVec, value_times, value_times, one_mulVec, a, b, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (lt_of_lt_of_le (by positivity) k0).ne', Complex.ofReal_one, one_mul])
  have eL : (K.party 0).lift = K.matrix * times ι := congrArg (K.matrix * ·) inverse
  obtain ⟨shape, stretch⟩ := mapOf_shape (R := K) range.1 sφ sι fun j => by
    obtain ⟨k, m, -, -, -, -, -, a, b, c, -⟩ := root j
    rw [a, b]; exact_mod_cast c
  refine ⟨mapOf K φ, ⟨eL ▸ shape, fun v => ?_⟩, fun g g' n hg' hg hn => ?_⟩
  · calc _ ≤ 6.2 ^ 2 * V * ∑ i, (mapOf K φ *ᵥ v) i ^ 2 / K.dev i.divNat ^ 2 := by
          rw [mul_sum]
          refine sum_le_sum fun i _ => ?_
          rw [← mul_div_assoc, le_div_iff₀ (pow_pos (hσ _).1 2), mul_comm]
          exact mul_le_mul_of_nonneg_right (hV _).2.1 (sq_nonneg _)
      _ ≤ 6.2 ^ 2 * V * ∑ i, v i ^ 2 / V := mul_le_mul_of_nonneg_left ((stretch v).trans (sum_le_sum fun i _ =>
          div_le_div_of_nonneg_left (sq_nonneg _) V0 (hV _).1)) (by positivity)
      _ = _ := by rw [← sum_div]; field_simp
  -- the centre
  set w := weighed ρ x n
  set h : Fin 256 → ℤ := fun t =>
    Spec.nearestUp (Spec.wide (σ.inverse x κ) (fun e => g e.castSucc * 2 ^ 16) t - Spec.wide (σ.phi x κ) w t) 16
  set X := K.matrix
  set ν : Fin (11 * 256) → ℝ := fun j => n j
  set g0 : Elt := (Party.head (m := 256) g').ofLp
  set gh := scaled (2 ^ 80)⁻¹ fun e : Fin 256 => g e.castSucc
  set ws : Elt := Xᵀ *ᵥ (weigh K *ᵥ ν)
  set e₂ : Elt := ws - scaled (2 ^ 96)⁻¹ w
  set e₁ : Elt := scaled (ρ.D / 2 ^ 80) h - (times ι' *ᵥ gh - times φ' *ᵥ scaled (2 ^ 96)⁻¹ w)
  set c : Fin (11 * 256) → ℝ := fun i => Spec.centre ρ x (σ.inverse x κ) (σ.phi x κ) g n i / 2 ^ 64
  set e₀ := c - (ν + X *ᵥ scaled (ρ.D / 2 ^ 80) h)
  have b0 : size e₀ ≤ 54 * 2⁻¹ ^ 64 := size_le_of_abs (by positivity) (by norm_num) (by norm_num) fun i => by
    have a := abs_le.1 (up_near (mul h (Spec.poly (Spec.flat x) i.divNat) i.modNat) 15)
    have e : c i = (n i * 2 ^ 64 + Spec.nearestUp (mul h (Spec.poly (Spec.flat x) i.divNat) i.modNat) 16 : ℤ) / 2 ^ 64 := rfl
    rw [show e₀ i = c i - (n i + (K.matrix *ᵥ scaled (ρ.D / 2 ^ 80) h) i) from rfl, e, matrix_mulVec, poly, times_scaled, Common.Negacyclic.mul_comm' _ h, ← mul_div_assoc,
      inv_mul_cancel₀ D0.ne', abs_le]
    push_cast at a ⊢
    constructor <;> linarith [a.1, a.2]
  have b1 : size e₁ ≤ 16 * (2520 * (0.504 * 2⁻¹ ^ 80)) := size_le_of_abs (by positivity) (by norm_num) (by norm_num)
    (shift_near _ _ _ _ D0.le D1)
  have b2 : size e₂ ≤ 16 * 2⁻¹ ^ 95 := size_le_of_abs (by positivity) (by norm_num) (by norm_num) (near n)
  have eg : gh = fun e : Fin 256 => at80 g e.castSucc := funext fun e => (div_eq_inv_mul ..).symm
  have b3 : size (gh - g0) ≤ 1.8 * 2⁻¹ ^ 64 := eg ▸ (size_head (at80 g - g')).trans hg
  have b4 : size gh ≤ 24 := eg ▸ (size_head (at80 g)).trans
    ((norm_le_norm_add_norm_sub' _ g').trans ((add_le_add hg' hg).trans (by norm_num)))
  have split : c - ((K.party 0).lift *ᵥ g0 + mapOf K φ *ᵥ ν) = e₀ + (X *ᵥ (times ι *ᵥ (gh - g0)) + (X *ᵥ (times (ι' - ι) *ᵥ gh) +
      (X *ᵥ (times (φ - φ') *ᵥ ws) + (X *ᵥ (times φ' *ᵥ e₂) + X *ᵥ e₁)))) := by
    rw [eL, mapOf]
    simp only [e₀, e₁, e₂, ws, X, times_sub, sub_mulVec, mulVec_sub, one_mulVec, ← mulVec_mulVec]
    abel
  have t1 := size_times hσ (by norm_num) (a := ι) zero_le_one (fun j => by
    obtain ⟨k, -, k0, -, l, -, -, a, -⟩ := root j
    rw [a, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, ← div_eq_mul_inv, one_pow]
    exact div_le_one_of_le₀ l (sq_nonneg _)) (gh - g0)
  have t2 := size_times hσ (by norm_num) (a := ι' - ι) (c := 2⁻¹ ^ 77) (by positivity) (fun j => by
    obtain ⟨k, -, k0, -, l, -, -, -, -, -, a, -⟩ := root j
    refine (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans ?_
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (le_trans (by positivity) k0) (norm_nonneg _)) a 2) gh
  have t3 := size_regular hσ (by norm_num) (a := φ - φ') (c := 2⁻¹ ^ 65) (s := 30) (by positivity) (by norm_num) (fun j => by
    obtain ⟨k, m, -, -, l, l', -, -, -, -, -, a⟩ := root j
    exact (mul_le_mul_of_nonneg_right (l.trans l') (norm_nonneg _)).trans a) (v := ν) hn
  have t4 := size_times hσ (by norm_num) (a := φ') (c := 2 ^ 11) (by positivity) (fun j => by
    obtain ⟨k, m, k0, -, l, l', -, -, a, -, -, b⟩ := root j
    have kp : 0 < k := lt_of_lt_of_le (by positivity) k0
    have mp : 0 < m := (pow_pos kp 2).trans_le l'
    have n1 : ‖value φ' j‖ ≤ m⁻¹ + ‖value (φ - φ') j‖ := by
      rw [value_sub, ← Complex.norm_of_nonneg (inv_pos.2 mp).le, ← a]
      exact norm_le_norm_add_norm_sub _ _
    have n2 := (mul_le_mul_of_nonneg_right l' (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left n1 mp.le)
    rw [mul_add, mul_inv_cancel₀ mp.ne'] at n2
    have n3 := mul_le_mul_of_nonneg_right k0 (mul_nonneg kp.le (norm_nonneg (value φ' j)))
    refine (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans ?_
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2) e₂
  have t5 := size_plain hσ (by norm_num) (c := 0.27) (by norm_num) (fun j => by
    obtain ⟨k, -, k0, k1, l, -⟩ := root j
    exact l.trans (pow_le_pow_left₀ (le_trans (by positivity) k0) k1 2)) e₁
  have total := (size_add _ _).trans (add_le_add b0 ((size_add _ _).trans (add_le_add
    (t1.trans (mul_le_mul_of_nonneg_left b3 (by norm_num))) ((size_add _ _).trans (add_le_add
    (t2.trans (mul_le_mul_of_nonneg_left b4 (by positivity))) ((size_add _ _).trans (add_le_add t3 ((size_add _ _).trans (add_le_add
    (t4.trans (mul_le_mul_of_nonneg_left b2 (by positivity))) (t5.trans (mul_le_mul_of_nonneg_left b1 (by norm_num))))))))))))
  rw [← split] at total
  refine (size_sq (c - ((K.party 0).lift *ᵥ g0 + mapOf K φ *ᵥ ν))).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _)
    (total.trans (le_trans (by norm_num) (show 0.87 * 2⁻¹ ^ 44 ≤ (2 : ℝ) ^ (-44.2 : ℝ) from ?_))) 2)
  rw [show (-44.2 : ℝ) = -0.2 + -(44 : ℕ) by norm_num, rpow_add two_pos, rpow_neg zero_le_two (44 : ℕ), rpow_natCast, inv_pow]
  refine mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_) (by positivity)
  rw [← rpow_natCast ((2 : ℝ) ^ (-0.2 : ℝ)), ← rpow_mul zero_le_two]; norm_num

end Glaze.Game.Fixed
