import Ml87.Glaze.Centred.Game.Proof.Fixed.Centre
import Ml87.Glaze.Centred.Game.Proof.Fixed.Sharp
import Ml87.Glaze.Groups.Proof.Fixed.Lines
-- A copy of `Ml87.Glaze.Joined.Proof.Fixed.Centre` for keys on small groups.
/-! # The map `M` and the widened centres of the printed program -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Finset Real Matrix Common.Negacyclic Pingo.Scores.Fixed Fixed.Centre
open Glaze.Proof
open Common (Pair)
open JointTest (polyMul conjugate)
open Fixed (at80)
variable {L : Line} {x : Pair} {κ : Fin 128 → ℤ}

/-- The quotients of the program before they are cut. -/
theorem weighed_cut (h : L ∈ lines) (n : Nonce) {d : ℤ} (hd : 0 < d) (t : Fin 256) : |(Spec.weighed L.toRow x n d t : ℝ) - 2 ^ 96 * ∑ p,
    polyMul (conjugate (Spec.poly (Spec.flat x) p)) (Spec.poly n p) t / ((L.checked x κ).dev p ^ 2 * d)| ≤ 3 := by
  rw [← sum_fiberwise univ (Spec.part L.toRow), mul_sum, Spec.weighed, Int.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun b _ => ?_).trans_eq (by simp))
  obtain ⟨p1, p2⟩ := variance_pos h b
  refine le_trans (le_of_eq (congrArg (|_ - ·|) ?_)) (cut_near _ _ (by positivity))
  simp only [Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, sum_mul, sum_div, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [dev_eq h, (mem_filter.1 hp).2]
  field_simp

theorem conj_poly' (p : Fin 15) : conj ((L.checked x κ).poly p) = scaled (L.D : ℝ)⁻¹ (conjugate (Spec.poly (Spec.flat x) p)) := conj_poly (ρ := L.toRow) (κ := κ) p
theorem weighed_near (h : L ∈ lines) (n : Nonce) (t : Fin 256) :
    |((L.checked x κ).matrixᵀ *ᵥ (weigh (L.checked x κ) *ᵥ fun j => (n j : ℝ)) - scaled (2 ^ 96)⁻¹ (Spec.weighed L.toRow x n L.D)) t| ≤ 2⁻¹ ^ 94 := by
  obtain ⟨-, -, -, D0, -⟩ := lines_var L h
  have a := abs_le.1 (weighed_cut (x := x) (κ := κ) h n (Int.natCast_pos.2 D0) t)
  have e : ((L.checked x κ).matrixᵀ *ᵥ (weigh (L.checked x κ) *ᵥ fun j => (n j : ℝ))) t = ∑ p,
      polyMul (conjugate (Spec.poly (Spec.flat x) p)) (Spec.poly n p) t / ((L.checked x κ).dev p ^ 2 * (L.D : ℤ)) := by
    simp only [transpose_mulVec, Finset.sum_apply, block_weigh]
    refine sum_congr rfl fun p _ => ?_
    rw [conj_poly']
    refine (times_scaled _ _ _ (Spec.poly n p) t).trans ?_
    rw [show polyMul (conjugate (Spec.poly (Spec.flat x) p)) (Spec.poly n p) t = mul _ _ t from rfl, Int.cast_natCast]
    ring
  rw [Pi.sub_apply, e, scaled, abs_le]
  constructor <;> linarith [a.1, a.2]

theorem centreProgram (hL : L ∈ lines) {σ : Series} (sharp : L.Sharp σ) (pass : L.Passes x κ) : ∃ M, L.Fills x κ M ∧
    ∀ g (g' : Vec 257) n, ‖g'‖ ≤ 23.6 → ‖at80 g - g'‖ ≤ 1.8 * 2⁻¹ ^ 64 → L.Regular x n → ∑ i, ((L.centre σ x κ g n i : ℝ) / 2 ^ 64 -
      (((L.checked x κ).party 0).lift *ᵥ (Party.head (m := 256) (√(1 + L.t) • g')).ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ (2 ^ (-44.4 : ℝ)) ^ 2 := by
  obtain ⟨-, -, -, D0, D1, -⟩ := lines_var L hL
  have D0 : (0 : ℝ) < L.D := by exact_mod_cast D0
  have D1 : (L.D : ℝ) ≤ 2520 := by exact_mod_cast D1
  have range := Rip.inRange (x := x) (κ := κ) hL
  obtain ⟨ι, φ, sι, sφ, exact⟩ := roots range pass.2 (len_le hL)
  obtain ⟨V, V0, hV⟩ := dev_mem (x := x) (κ := κ) hL
  have key := sharp.key x κ pass
  have poly : ∀ p, (L.checked x κ).poly p = _ := poly_eq (ρ := L.toRow) (x := x) (κ := κ)
  obtain ⟨s1, s2⟩ := root_mem hL
  have ρ1 := abs_le.1 (consts hL).root
  have near := weighed_near (x := x) (κ := κ) hL
  set K := L.checked x κ
  have hσ : ∀ p, 0 < K.dev p ∧ K.dev p ≤ 44500 := fun p => ⟨range.1 p, (hV p).2.2.2⟩
  set ι₀ := scaled (L.D / 2 ^ 96) (σ.inverse x κ)
  set inv : Fin 256 → ℤ := fun t => ms (σ.inverse x κ t) L.follow.root96 96
  set ι' := scaled (L.D / 2 ^ 96) inv
  set s := √(1 + L.t)
  set φ' := scaled (L.D / 2 ^ 96) (σ.phi x κ)
  -- the values at one root
  have root : ∀ j, ∃ k m : ℝ, 2⁻¹ ^ 10 ≤ k ∧ k ≤ 0.27 ∧ K.load j ≤ k ^ 2 ∧ k ^ 2 ≤ m ∧ value K.kappa j = k ∧ value ι j = (k⁻¹ : ℝ) ∧
      value φ j = (m⁻¹ : ℝ) ∧ 2 * m⁻¹ - m⁻¹ * K.load j * m⁻¹ = k⁻¹ * k⁻¹ ∧ k * ‖value (ι₀ - ι) j‖ ≤ 2⁻¹ ^ 77 ∧
      m * ‖value (φ - φ') j‖ ≤ 2⁻¹ ^ 65 := fun j => by
    obtain ⟨k, e, k0, k1, l, a, b⟩ := exact j
    have kp : 0 < k := lt_of_lt_of_le (by positivity) k0
    obtain ⟨c, d⟩ := key j
    rw [e, Complex.ofReal_re] at c d
    have s := sq_sqrt (sub_nonneg.2 ((div_le_one (pow_pos kp 2)).2 l))
    have s0 := sqrt_nonneg (1 - K.load j / k ^ 2)
    generalize √(1 - K.load j / k ^ 2) = y at *
    have mp : 0 < k ^ 2 * (1 + y) := by positivity
    have rel : ∀ (m : ℝ) (a : Elt) (z : Fin 256 → ℤ), 0 < m → value a j = (m⁻¹ : ℝ) → m * ‖value (scaled (L.D / 2 ^ 96) z - a) j‖ =
        ‖m * value (fun t => L.D * z t / 2 ^ 96) j - 1‖ := fun m a z m0 h => by
      rw [show (1 : ℂ) = m * value a j by rw [h, ← Complex.ofReal_mul, mul_inv_cancel₀ m0.ne', Complex.ofReal_one], ← mul_sub,
        ← value_sub, norm_mul, Complex.norm_of_nonneg m0.le,
        show scaled (L.D / 2 ^ 96) z = fun t => (L.D * z t / 2 ^ 96 : ℝ) from funext fun t => div_mul_eq_mul_div ..]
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
  set w := Spec.weighed L.toRow x n L.D
  set h : Fin 256 → ℤ := fun t =>
    Spec.nearestUp (Spec.wide inv (fun e => g e.castSucc * 2 ^ 16) t - Spec.wide (σ.phi x κ) w t) 16
  set X := K.matrix
  set ν : Fin (15 * 256) → ℝ := fun j => n j
  set g0 : Elt := (Party.head (m := 256) g').ofLp
  set gh := scaled (2 ^ 80)⁻¹ fun e : Fin 256 => g e.castSucc
  set ws : Elt := Xᵀ *ᵥ (weigh K *ᵥ ν)
  set e₂ : Elt := ws - scaled (2 ^ 96)⁻¹ w
  set e₁ : Elt := scaled (L.D / 2 ^ 80) h - (times ι' *ᵥ gh - times φ' *ᵥ scaled (2 ^ 96)⁻¹ w)
  set c : Fin (15 * 256) → ℝ := fun i => L.centre σ x κ g n i / 2 ^ 64
  set e₀ := c - (ν + X *ᵥ scaled (L.D / 2 ^ 80) h)
  have b0 : size e₀ ≤ 62 * 2⁻¹ ^ 64 := size_le_of_abs (by positivity) (by norm_num) (by norm_num) fun i => by
    have a := abs_le.1 (up_near (mul h (Spec.poly (Spec.flat x) i.divNat) i.modNat) 15)
    have e : c i = (n i * 2 ^ 64 + Spec.nearestUp (mul h (Spec.poly (Spec.flat x) i.divNat) i.modNat) 16 : ℤ) / 2 ^ 64 := rfl
    rw [show e₀ i = c i - (n i + (K.matrix *ᵥ scaled (L.D / 2 ^ 80) h) i) from rfl, e, matrix_mulVec, poly, times_scaled, Common.Negacyclic.mul_comm' _ h, ← mul_div_assoc,
      inv_mul_cancel₀ D0.ne', abs_le]
    push_cast at a ⊢
    constructor <;> linarith [a.1, a.2]
  have b1 : size e₁ ≤ 16 * (2520 * (0.504 * 2⁻¹ ^ 80)) := size_le_of_abs (by positivity) (by norm_num) (by norm_num)
    (shift_near _ _ _ _ D0.le D1)
  have b2 : size e₂ ≤ 16 * 2⁻¹ ^ 94 := size_le_of_abs (by positivity) (by norm_num) (by norm_num) (near n)
  have eg : gh = fun e : Fin 256 => at80 g e.castSucc := funext fun e => (div_eq_inv_mul ..).symm
  have b3 : size (gh - g0) ≤ 1.8 * 2⁻¹ ^ 64 := eg ▸ (size_head (at80 g - g')).trans hg
  have b4 : size gh ≤ 24 := eg ▸ (size_head (at80 g)).trans
    ((norm_le_norm_add_norm_sub' _ g').trans ((add_le_add hg' hg).trans (by norm_num)))
  have scale : times (s • ι) = s • times ι := by ext k e; simp only [times, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
  have split : c - ((K.party 0).lift *ᵥ (s • g0) + mapOf K φ *ᵥ ν) = e₀ + (X *ᵥ (times (s • ι) *ᵥ (gh - g0)) + (X *ᵥ (times (ι' - s • ι) *ᵥ gh) +
      (X *ᵥ (times (φ - φ') *ᵥ ws) + (X *ᵥ (times φ' *ᵥ e₂) + X *ᵥ e₁)))) := by
    rw [eL, mapOf]
    simp only [e₀, e₁, e₂, ws, X, times_sub, scale, sub_mulVec, mulVec_sub, one_mulVec, ← mulVec_mulVec, mulVec_smul, smul_mulVec]
    abel
  have t1 := size_times hσ (by norm_num) (a := s • ι) (c := 1.001) (by norm_num) (fun j => by
    obtain ⟨k, -, k0, -, l, -, -, a, -⟩ := root j
    have kp : 0 < k := lt_of_lt_of_le (by positivity) k0
    rw [value_smul, a, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans ?_
    rw [← mul_pow, mul_left_comm, mul_inv_cancel₀ kp.ne', mul_one]
    exact pow_le_pow_left₀ (by linarith) s2 2) (gh - g0)
  have t2 := size_times hσ (by norm_num) (a := ι' - s • ι) (c := 2⁻¹ ^ 76) (by positivity) (fun j => by
    obtain ⟨k, -, k0, k1, l, -, -, a, -, -, b, -⟩ := root j
    have kp : 0 < k := lt_of_lt_of_le (by positivity) k0
    set r : ℝ := L.follow.root96 / 2 ^ 96
    have r1 : |r - s| ≤ 2⁻¹ ^ 96 := abs_le.2 ⟨by simp only [r]; linarith [ρ1.1], by simp only [r]; linarith [ρ1.2]⟩
    have r2 : |r| ≤ 1.002 := abs_le.2 ⟨by linarith [(abs_le.1 r1).1], by linarith [(abs_le.1 r1).2]⟩
    have n1 : ‖value (ι' - r • ι₀) j‖ ≤ 256 * (2520 / 2 ^ 97) := value_le (fun t => by
      have := nearest_near (σ.inverse x κ t * L.follow.root96) 95
      rw [show (ι' - r • ι₀) t = L.D / 2 ^ 96 * (Spec.nearest (σ.inverse x κ t * L.follow.root96) (95 + 1) - (σ.inverse x κ t * L.follow.root96 : ℤ) / 2 ^ (95 + 1)) by
        simp only [ι', ι₀, r, scaled, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rw [show inv t = Spec.nearest _ 96 from rfl]; ring, abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul (div_le_div_of_nonneg_right D1 (by positivity)) this (abs_nonneg _) (by positivity)).trans (by norm_num)) j
    have e : value (ι' - s • ι) j = value (ι' - r • ι₀) j + ((r : ℝ) * value (ι₀ - ι) j + (r - s : ℝ) * value ι j) := by
      simp only [value_sub, value_smul]; push_cast; ring
    have n2 : ‖value (ι' - s • ι) j‖ ≤ 256 * (2520 / 2 ^ 97) + (1.002 * ‖value (ι₀ - ι) j‖ + 2⁻¹ ^ 96 * k⁻¹) := by
      rw [e]
      refine norm_add_le_of_le n1 (norm_add_le_of_le (norm_mul_le_of_le ((Complex.norm_real _).trans_le r2) le_rfl) (norm_mul_le_of_le ((Complex.norm_real _).trans_le r1) ?_))
      rw [a, Complex.norm_of_nonneg (inv_pos.2 kp).le]
    have n3 := mul_le_mul_of_nonneg_left n2 kp.le
    rw [mul_add, mul_add, mul_left_comm k 1.002, mul_left_comm k _ k⁻¹, mul_inv_cancel₀ kp.ne'] at n3
    refine (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans ?_
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2) gh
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
  refine (size_sq (c - ((K.party 0).lift *ᵥ (s • g0) + mapOf K φ *ᵥ ν))).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _)
    (total.trans (le_trans (by norm_num) (show 0.757 * 2⁻¹ ^ 44 ≤ (2 : ℝ) ^ (-44.4 : ℝ) from ?_))) 2)
  rw [show (-44.4 : ℝ) = -0.4 + -(44 : ℕ) by norm_num, rpow_add two_pos, rpow_neg zero_le_two (44 : ℕ), rpow_natCast, inv_pow]
  refine mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_) (by positivity)
  rw [← rpow_natCast ((2 : ℝ) ^ (-0.4 : ℝ)), ← rpow_mul zero_le_two]; norm_num

end Glaze.Game.Joined.Fix
