import Pingo.Scores.Proof.Fixed.Plan
import Pingo.Scores.Proof.Fixed.CentreRoot
import Pingo.Scores.Proof.Exact

/-! # The centre of the nonce -/
noncomputable section
namespace Pingo.Scores.Fixed
open Finset hiding val
open Real Matrix Common.Negacyclic Pingo.Coin Pingo.Relation Pingo.Squares Pingo.Scores.Proof
open Glaze (Elt avg times Checked)
open Glaze.Proof

theorem row_widths : ∀ r ∈ rows, r.dev1 ^ 2 / r.active ≤ 4408333333 ∧ r.dev2 ^ 2 / r.active ≤ r.dev1 ^ 2 / r.active + 5592406 ∧
    100 * (r.dev1 ^ 2 / r.active) + 3844 * 5592406 ≤ 3844 * (r.dev2 ^ 2 / r.active) := by decide +kernel

theorem variance_cast (r : Row) (j : Fin 11) :
    (variance r (decide (5 ≤ j.val)) : ℝ) = if j.val < 5 then (variances r).1 else (variances r).2 := by
  by_cases h : j.val < 5
  · rw [if_pos h, decide_eq_false (by omega)]; exact Int.cast_natCast _
  · rw [if_neg h, decide_eq_true (by omega)]
    show (((r.dev2 ^ 2 / r.active : ℕ) - 5592406 : ℤ) : ℝ) = _
    rw [Int.cast_sub, Int.cast_natCast]; rfl

theorem whole_smul (c : ℝ) (a : Fin 128 → ℝ) : c • whole a = whole (c • a) := funext fun m => by
  simp only [whole, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem val_near {a b : Fin 128 → ℝ} {c : ℝ} (h : ∀ t, |a t - c * b t| ≤ 2) (k : ℕ) : |val a k - c * val b k| ≤ 512 := by
  have e : c * val b k = val (c • b) k := by simp only [val, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  rw [e, val_sub]; exact val_le (e := a - c • b) h k

theorem phi_identity {K g : ℝ} (h : g * K ^ 2 ≤ 0.99) : 2 * (K ^ 2 / (1 + √(1 - g * K ^ 2))) -
    K ^ 2 / (1 + √(1 - g * K ^ 2)) * g * (K ^ 2 / (1 + √(1 - g * K ^ 2))) = K * K := by
  have s := sq_sqrt (show 0 ≤ 1 - g * K ^ 2 by linarith)
  have p : 0 < 1 + √(1 - g * K ^ 2) := by positivity
  generalize √(1 - g * K ^ 2) = y at s p ⊢
  field_simp; linear_combination (-K ^ 2) * s

theorem load_floor {r : Row} {x : Fin 11 → Fin 256 → ℤ} {D : ℤ} (h : Wide r) (hD : 0 < D) (g : gamma r x D 0 ≤ 0.0075) (k : Fin 128) :
    |((atRoots (load r x D) k / 2 ^ 120 : ℤ) : ℝ) - 2 ^ 120 * val (fun t => gamma r x D (t.castLE (by omega))) k| ≤ 514 := by
  have g0 : 0 ≤ gamma r x D 0 := (abs_nonneg _).trans (gamma_le h hD 0)
  have h1 := atRoots_near (load r x D) k (M := 2 ^ 120 * gamma r x D 0 + 2) (by positivity) fun t _ => by
    have a1 := abs_le.1 (load_near (x := x) h hD t)
    have a2 := abs_le.1 (gamma_le (x := x) h hD (t.castLE (by omega)))
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h2 := val_near (load_near (x := x) h hD) k
  have h3 := floor_pow (atRoots (load r x D) k) 120
  have h4 : |(atRoots (load r x D) k : ℝ) / 2 ^ 120 - val (fun t => load r x D t) k| ≤ 1 := by
    rw [div_sub' (by positivity), abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), div_le_one (by positivity)]
    refine h1.trans ?_
    norm_num at g ⊢; linarith
  generalize ((atRoots (load r x D) k / 2 ^ 120 : ℤ) : ℝ) = a, (atRoots (load r x D) k : ℝ) / 2 ^ 120 = b,
    val (fun t => (load r x D t : ℝ)) k = c, 2 ^ 120 * val (fun t : Fin 128 => gamma r x D (t.castLE (by omega))) k = d at h2 h3 h4 ⊢
  rw [abs_le] at *
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem size_head (y : Glaze.Vec 257) : size (fun e : Fin 256 => y e.castSucc) ≤ ‖y‖ := size_le (norm_nonneg y) (by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc (n := 256)]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (y (Fin.last 256))])

set_option maxHeartbeats 800000 in
theorem centrePart : CentrePart := by
  intro r hr D x D0 ⟨scaled, pass⟩
  obtain ⟨v1, v2⟩ := variances_ge hr
  obtain ⟨w1, w2, w3⟩ := row_widths r hr
  have hw := (rowsWide_proof r hr).1
  have hB := (tuned_of hr).deviation
  obtain ⟨room, -, -, small, -⟩ := room_proof r x pass
  set R := x.checked r with eR
  set z := scaledRest D x
  have Dp : (0 : ℝ) < D := by exact_mod_cast D0
  have V1 : (variances r).1 ≤ 4408333333 := by simp only [variances]; exact_mod_cast w1
  have V2 : (variances r).2 ≤ (variances r).1 := by
    have := (Nat.cast_le (α := ℝ)).2 w2
    rw [Nat.cast_add, Nat.cast_ofNat] at this
    simp only [variances]; linarith
  have V3 : (variances r).1 ≤ 6.2 ^ 2 * (variances r).2 := by
    have := (Nat.cast_le (α := ℝ)).2 w3
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at this
    simp only [variances, Nat.cast_ofNat] at this ⊢; linarith
  have d2 : ∀ p, R.dev p ^ 2 = variance r (decide (5 ≤ p.val)) := fun p => (dev_sq hr x p).trans (variance_cast r p).symm
  have dm : ∀ p, (variances r).2 ≤ R.dev p ^ 2 ∧ R.dev p ^ 2 ≤ (variances r).1 := fun p => by
    rw [dev_sq hr]; split_ifs <;> constructor <;> linarith
  have hσ : ∀ p, 0 < R.dev p ∧ R.dev p ≤ 66396 := fun p =>
    ⟨sqrt_pos.2 (by split_ifs <;> linarith), (abs_le_of_sq_le_sq' ((dm p).2.trans (V1.trans (by norm_num))) (by norm_num)).2⟩
  have poly : ∀ p, R.poly p = (D : ℝ)⁻¹ • lift (z p) := fun p => funext fun t => (scaled p t).trans (div_eq_inv_mul _ _)
  -- the values at the roots
  have hϖ : 6000000 ≤ varpi := by
    rw [varpi, le_div_iff₀ Relation.delta_pos]; linarith [delta_mem.2]
  set γ : Fin 128 → ℝ := fun t => gamma r z D (t.castLE (by omega))
  set kv : ℕ → ℝ := fun j => val (fun t => x.kappa t) j / varpi
  have eΓ : ∀ j, R.load j = val γ j := fun j => by
    have e : gamma r z D = ∑ p, (scale r D p)⁻¹ • mul (lift (z p)) (conj (lift (z p))) := funext fun t => by
      rw [gamma, Finset.sum_apply]; exact sum_congr rfl fun p _ => div_eq_inv_mul _ _
    have := value_whole' γ j
    rw [whole_of_conj conj_gamma, e, value_sum] at this
    simp only [value_smul, value_gram] at this
    rw [Checked.load]
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [poly, value_smul, norm_mul, d2, scale, ← Complex.ofReal_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1; field_simp
  have eκ : ∀ j, Glaze.value R.kappa j = kv j := fun j => by
    have := conj_value pass.1 j
    rw [← Complex.conj_eq_iff_re.1 this, value_kappa]
  have facts : ∀ j : Fin 256, 2⁻¹ ^ 10 ≤ kv j ∧ kv j ≤ 0.086 ∧ 0 ≤ val γ j ∧ val γ j ≤ 0.99 * kv j ^ 2 := fun j => by
    have a := pass.2.1 j; have b := room j; have c := pass.2.2.1 j
    have ω : 0.01 ≤ R.reserve := le_max_of_le_right (by rw [le_div_iff₀ (by linarith)]; linarith)
    have ω1 : R.reserve < 1 := max_lt ((div_lt_one (by linarith)).2 (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
    rw [Checked.kappaSq, div_le_iff₀ (by linarith), eΓ] at c
    rw [eκ, Complex.ofReal_re] at a b c
    exact ⟨a, by linarith, eΓ j ▸ load_nonneg R j, c.trans (by nlinarith [sq_nonneg (kv j)])⟩
  set K : Fin 128 → ℝ := fun k => (kv k)⁻¹
  have at128 : ∀ k : Fin 128, 2⁻¹ ^ 10 ≤ kv k ∧ kv k ≤ 0.086 ∧ 0 ≤ val γ k ∧ val γ k ≤ 0.99 * kv k ^ 2 := fun k =>
    facts (k.castLE (by omega))
  have hK : ∀ k : Fin 128, 0 < kv k ∧ 11 ≤ K k ∧ K k ≤ 1024 ∧ val γ k * K k ^ 2 ≤ 0.99 ∧ val γ k ≤ 0.0075 := fun k => by
    obtain ⟨a, b, c, d⟩ := at128 k
    have p : 0 < kv k := lt_of_lt_of_le (by positivity) a
    refine ⟨p, (le_inv_comm₀ (by norm_num) p).2 (by linarith), (inv_le_comm₀ p (by norm_num)).2 (by linarith), ?_, by nlinarith⟩
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact d
  have γ0 : gamma r z D 0 ≤ 0.0075 := by
    have := congrFun (back_val γ) 0
    rw [back] at this
    refine this.symm.trans_le ((div_le_iff₀ (by norm_num)).2 ((sum_le_card_nsmul _ _ 0.0075 fun k _ => ?_).trans (by norm_num)))
    simpa [wave] using (hK k).2.2.2.2
  set F : Fin 128 → ℝ := fun k => K k ^ 2 / (1 + √(1 - val γ k * K k ^ 2))
  have hF : ∀ k, 0 ≤ F k ∧ F k ≤ K k ^ 2 := fun k => ⟨by positivity, div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sqrt_nonneg _))⟩
  have hi : ∀ k, |(inverseAt x.kappa k : ℝ) - 2 ^ 96 * K k| ≤ 2 := fun k => by
    have a := atRoots_near x.kappa k (M := 2 ^ 18) (by positivity) fun t _ => by exact_mod_cast (small hB t).le
    have := inverse_near (k := kv k) (ϖ := varpi) (A := atRoots x.kappa k) (at128 k).1 (at128 k).2.1 hϖ (by
      rw [show varpi * kv k = val (fun t => x.kappa t) k from mul_div_cancel₀ _ Squares.varpi_pos.ne']; exact a.trans_eq (by norm_num))
    rwa [div_eq_mul_inv] at this
  set f : Fin 128 → ℤ := fun k => let j := inverseAt x.kappa k ^ 2 / 2 ^ 96
    j * 2 ^ 96 / (2 ^ 96 + isqrt ((2 ^ 96 - atRoots (load r z D) k / 2 ^ 120 * j / 2 ^ 120) * 2 ^ 96))
  have hf : ∀ k, |(f k : ℝ) - 2 ^ 96 * F k| ≤ 700 * K k ^ 2 := fun k =>
    phi_near (hK k).2.1 (hK k).2.2.1 (at128 k).2.2.1 (hK k).2.2.2.1 (hi k) (load_floor hw D0 γ0 k)
  have K2 : ∀ k, 121 ≤ K k ^ 2 ∧ K k ^ 2 ≤ 2 ^ 20 := fun k => by
    obtain ⟨-, a, b, -⟩ := hK k; constructor <;> nlinarith
  have bi := back_near (a := inverseAt x.kappa) fun k => by
    have := abs_le.1 (hi k); obtain ⟨-, a, b, -⟩ := hK k
    rw [abs_le]; norm_num at this ⊢; constructor <;> linarith
  have bf := back_near (a := f) fun k => by
    have := abs_le.1 (hf k); have := hF k; have := K2 k
    rw [abs_le]; norm_num at *; constructor <;> linarith
  set ι : Elt := whole (back K)
  set φ : Elt := whole (back F)
  set ι' : Elt := (2 ^ 96 : ℝ)⁻¹ • lift (whole (inv x.kappa))
  set φ' : Elt := (2 ^ 96 : ℝ)⁻¹ • lift (whole (phi r D z x.kappa))
  have root : ∀ j : Fin 256, ∃ k : Fin 128, R.load j = val γ k ∧ Glaze.value R.kappa j = kv k ∧ Glaze.value ι j = K k ∧
      Glaze.value φ j = F k ∧ ‖Glaze.value (ι' - ι) j‖ ≤ 2⁻¹ ^ 86 ∧ ‖Glaze.value (φ' - φ) j‖ ≤ 2⁻¹ ^ 86 * K k ^ 2 := fun j => by
    obtain ⟨k, h1, h2⟩ := value_back j
    refine ⟨k, (eΓ j).trans (h1 _), (eκ j).trans (by simp only [kv, h1]), h2 _, h2 _, ?_, ?_⟩ <;>
      rw [value_sub, value_smul, h2, lift_whole, value_whole', h1, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
    · have a := abs_le.1 (bi k); have b := abs_le.1 (hi k)
      simp only [inv] at a ⊢; norm_num at a b ⊢; constructor <;> linarith
    · have a := abs_le.1 (bf k); have b := abs_le.1 (hf k); have c := K2 k
      change _ ≤ (2 ^ 96)⁻¹ * val (fun t => (fromRoots f t / 2 ^ 127 : ℤ)) k - F k ∧
        (2 ^ 96)⁻¹ * val (fun t => (fromRoots f t / 2 ^ 127 : ℤ)) k - F k ≤ _
      generalize val (fun t => ((fromRoots f t / 2 ^ 127 : ℤ) : ℝ)) k = y at a ⊢
      norm_num at a b c ⊢; constructor <;> linarith
  have inverse : (times R.kappa)⁻¹ = times ι := Matrix.inv_eq_left_inv (matrix_ext fun u j => by
    obtain ⟨k, -, a, b, -⟩ := root j
    rw [← mulVec_mulVec, value_times, value_times, one_mulVec, a, b, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (hK k).1.ne', Complex.ofReal_one, one_mul])
  have eL : (x.party r 0).lift = R.matrix * times ι := congrArg (R.matrix * ·) inverse
  obtain ⟨shape, stretch⟩ := mapOf_shape (R := R) (fun p => (hσ p).1) (φ := φ) (ι := ι) (conj_whole _) (conj_whole _) fun j => by
    obtain ⟨k, a, -, b, c, -⟩ := root j
    rw [a, b, c]
    have : 2 * F k - F k * val γ k * F k = K k * K k := phi_identity (hK k).2.2.2.1
    exact_mod_cast this
  refine ⟨mapOf R φ, eL ▸ shape, fun v => ?_, fun g g' n hg hg' hn => ?_⟩
  · have p2 : 0 < (variances r).2 := by linarith
    calc _ ≤ (variances r).1 * ∑ i, (mapOf R φ *ᵥ v) i ^ 2 / R.dev i.divNat ^ 2 := by
          rw [mul_sum]
          refine sum_le_sum fun i _ => ?_
          rw [← mul_div_assoc, le_div_iff₀ (pow_pos (hσ _).1 2), mul_comm]
          exact mul_le_mul_of_nonneg_right (dm _).2 (sq_nonneg _)
      _ ≤ 6.2 ^ 2 * (variances r).2 * ∑ i, v i ^ 2 / (variances r).2 := by
          refine mul_le_mul V3 (stretch v |>.trans (sum_le_sum fun i _ => ?_)) (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) p2.le)
          exact div_le_div_of_nonneg_left (sq_nonneg _) p2 (dm _).1
      _ = _ := by rw [← sum_div]; field_simp
  -- the centre
  set w : Fin 256 → ℤ := fun t => ∑ p : Bool, (∑ j with decide (5 ≤ j.val) = p,
    spin (adjoint (z j)) (fun e => n (finProdFinEquiv (j, e))) t) * 2 ^ 96 / (D * variance r p) with ew
  set pull : Fin 256 → ℤ := fun t =>
    (spin (whole (inv x.kappa)) (fun e => g e.castSucc) t * 2 ^ 16 - spin (whole (phi r D z x.kappa)) w t) / 2 ^ 112 with ep
  set X := R.matrix
  set ν : Fin (11 * 256) → ℝ := fun j => n j
  set g0 : Elt := (Glaze.Party.head (m := 256) g').ofLp
  set gh : Elt := (2 ^ 80 : ℝ)⁻¹ • lift fun e => g e.castSucc
  set ws : Elt := Xᵀ *ᵥ (weigh R *ᵥ ν)
  set e₂ : Elt := ws - (2 ^ 96 : ℝ)⁻¹ • lift w
  set e₁ : Elt := (2 ^ 80 : ℝ)⁻¹ • lift pull - (times ι' *ᵥ gh - times φ' *ᵥ ((2 ^ 96 : ℝ)⁻¹ • lift w))
  set e₀ : Fin (11 * 256) → ℝ := fun i => (centreOf r D z x.kappa g n i : ℝ) / 2 ^ 64 - (ν + X *ᵥ ((2 ^ 80 : ℝ)⁻¹ • lift pull)) i
  have tsmul : ∀ (c : ℝ) (a u : Elt), times (c • a) *ᵥ u = c • mul a u := fun c a u => funext fun k => by
    simp only [times, mulVec, dotProduct, mul, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  have msmul : ∀ (c : ℝ) (a u : Elt), mul a (c • u) = c • mul a u := fun c a u => mulVec_smul (times a) c u
  have b0 : size e₀ ≤ 54 * 2⁻¹ ^ 64 := size_le_of_abs (by positivity) (by norm_num) (by norm_num) fun i => by
    have a := floor_near (spin (z i.divNat) pull i.modNat) (show 0 < D * 2 ^ 16 by positivity)
    have e : e₀ i = (((spin (z i.divNat) pull i.modNat / (D * 2 ^ 16) : ℤ) : ℝ) -
        spin (z i.divNat) pull i.modNat / (D * 2 ^ 16 : ℤ)) / 2 ^ 64 := by
      have c : centreOf r D z x.kappa g n i = n i * 2 ^ 64 + spin (z i.divNat) pull i.modNat / (D * 2 ^ 16) := rfl
      have s := congrFun (lift_spin (z i.divNat) pull) i.modNat
      simp only [e₀, c, Pi.add_apply, X, matrix_mulVec, poly, tsmul, msmul, Pi.smul_apply, smul_eq_mul, ← s, ν, Int.cast_add,
        Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), inv_pow, ← one_div]
    gcongr
  have b1 : size e₁ ≤ 16 * 2⁻¹ ^ 80 := size_le_of_abs (by positivity) (by norm_num) (by norm_num) fun t => by
    have a := floor_pow (spin (whole (inv x.kappa)) (fun e => g e.castSucc) t * 2 ^ 16 - spin (whole (phi r D z x.kappa)) w t) 112
    have s1 := congrFun (lift_spin (whole (inv x.kappa)) fun e => g e.castSucc) t
    have s2 := congrFun (lift_spin (whole (phi r D z x.kappa)) w) t
    have e : e₁ t = ((pull t : ℝ) - ((spin (whole (inv x.kappa)) (fun e => g e.castSucc) t * 2 ^ 16 -
        spin (whole (phi r D z x.kappa)) w t : ℤ) : ℝ) / 2 ^ 112) / 2 ^ 80 := by
      simp only [e₁, ι', φ', gh, tsmul, msmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← s1, ← s2, Int.cast_sub, Int.cast_mul,
        Int.cast_pow, Int.cast_ofNat]
      ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80), inv_pow, ← one_div]
    gcongr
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
      have vp : (0 : ℝ) < variance r p := by exact_mod_cast variance_pos hw p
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
  have b3 : size (gh - g0) ≤ 2⁻¹ ^ 63 := (size_head (at80 g - g')).trans hg
  have b4 : size gh ≤ 24.03 := (size_head (at80 g)).trans ((norm_le_norm_add_norm_sub' _ g').trans ((add_le_add hg' hg).trans (by norm_num)))
  have b5 : ∑ i, ν i ^ 2 / R.dev i.divNat ^ 2 ≤ 1433 ^ 2 := (sum_le_card_nsmul _ _ (27 ^ 2) fun i _ => by
    rw [div_le_iff₀ (pow_pos (hσ _).1 2), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hn i) 2).trans (by norm_num)
  have tsub : ∀ a b : Elt, times (a - b) = times a - times b := fun a b => by
    ext k e; simp only [times, Pi.sub_apply, Matrix.sub_apply]; split_ifs <;> ring
  have split : (fun i => (centreOf r D z x.kappa g n i : ℝ) / 2 ^ 64 - ((x.party r 0).lift *ᵥ g0 + mapOf R φ *ᵥ ν) i) =
      e₀ + (X *ᵥ (times ι *ᵥ (gh - g0)) + (X *ᵥ (times (ι' - ι) *ᵥ gh) + (X *ᵥ (times (φ - φ') *ᵥ ws) +
        (X *ᵥ (times φ' *ᵥ e₂) + X *ᵥ e₁)))) := by
    rw [← mulVec_add, ← mulVec_add, ← mulVec_add, ← mulVec_add, eL, mapOf]
    have : times ι *ᵥ (gh - g0) + (times (ι' - ι) *ᵥ gh + (times (φ - φ') *ᵥ ws + (times φ' *ᵥ e₂ + e₁))) =
        (2 ^ 80 : ℝ)⁻¹ • lift pull - (times ι *ᵥ g0 - times φ *ᵥ ws) := by
      simp only [e₁, e₂, tsub, sub_mulVec, mulVec_sub]; abel
    rw [this]
    funext i
    simp only [e₀, ws, Pi.add_apply, Pi.sub_apply, sub_mulVec, mulVec_sub, one_mulVec, ← mulVec_mulVec, X]
    ring
  have l1 : ∀ j, R.load j ≤ 1 := fun j => by obtain ⟨k, a, -⟩ := root j; linarith [(hK k).2.2.2.2]
  have t1 := size_times hσ (by norm_num) (a := ι) zero_le_one (fun j => by
    obtain ⟨k, a, -, b, -⟩ := root j
    rw [a, b, Complex.norm_real, Real.norm_eq_abs, sq_abs]; linarith [(hK k).2.2.2.1]) (gh - g0)
  have t2 := size_times hσ (by norm_num) (a := ι' - ι) (c := 2⁻¹ ^ 86) (by positivity) (fun j => by
    obtain ⟨k, -, -, -, -, b, -⟩ := root j
    exact (mul_le_of_le_one_left (sq_nonneg _) (l1 j)).trans (pow_le_pow_left₀ (norm_nonneg _) b 2)) gh
  have t3 := size_pull hσ (by norm_num) (a := φ - φ') (c := 2⁻¹ ^ 86) (by positivity) (by norm_num) (fun j => by
    obtain ⟨k, a, -, -, -, -, b⟩ := root j
    rw [value_sub, norm_sub_rev, ← value_sub, a]
    refine (mul_le_mul_of_nonneg_left b (at128 k).2.2.1).trans ?_
    rw [mul_left_comm]; exact mul_le_of_le_one_right (by positivity) (by linarith [(hK k).2.2.2.1])) b5
  have t4 := size_times hσ (by norm_num) (a := φ') (c := 2 ^ 11) (by positivity) (fun j => by
    obtain ⟨k, a, -, -, c, -, b⟩ := root j
    have n1 : ‖Glaze.value φ' j‖ ≤ 2 * K k ^ 2 := by
      rw [value_sub] at b
      refine (norm_le_norm_add_norm_sub' _ (Glaze.value φ j)).trans ?_
      rw [c, Complex.norm_real, Real.norm_of_nonneg (hF k).1, ← c]
      rw [two_mul]
      exact add_le_add (hF k).2 (b.trans (mul_le_of_le_one_left (sq_nonneg _) (by norm_num)))
    rw [a]
    calc _ ≤ val γ k * (2 * K k ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n1 2) (at128 k).2.2.1
      _ = 4 * (val γ k * K k ^ 2) * K k ^ 2 := by ring
      _ ≤ 4 * 1 * 2 ^ 20 := by gcongr; exacts [by linarith [(hK k).2.2.2.1], (K2 k).2]
      _ = _ := by norm_num) e₂
  have t5 := size_plain hσ (by norm_num) l1 e₁
  have total := (size_add _ _).trans (add_le_add b0 ((size_add _ _).trans (add_le_add
    (t1.trans (mul_le_mul_of_nonneg_left b3 (by norm_num))) ((size_add _ _).trans (add_le_add
    (t2.trans (mul_le_mul_of_nonneg_left b4 (by positivity))) ((size_add _ _).trans (add_le_add t3 ((size_add _ _).trans (add_le_add
    (t4.trans (mul_le_mul_of_nonneg_left b2 (by positivity))) (t5.trans (mul_le_mul_of_nonneg_left b1 (by norm_num))))))))))))
  rw [← split] at total
  rw [← size_sq]
  refine pow_le_pow_left₀ (norm_nonneg _) (total.trans (le_trans ?_ (show 1.07 * 2⁻¹ ^ 47 ≤ (2 : ℝ) ^ (-46.9 : ℝ) from ?_))) 2
  · norm_num
  · rw [show (-46.9 : ℝ) = 0.1 + -(47 : ℕ) by norm_num, rpow_add two_pos, rpow_neg zero_le_two, rpow_natCast, inv_pow]
    refine mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_) (by positivity)
    rw [← rpow_natCast ((2 : ℝ) ^ (0.1 : ℝ)), ← rpow_mul zero_le_two]; norm_num

end Pingo.Scores.Fixed
