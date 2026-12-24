import RerandomisableKeys.SlotsRing
import RerandomisableKeys.SlotsOrbitsA
import RerandomisableKeys.SlotsOrbitsB
import RerandomisableKeys.SlotsOrbitsC
import RerandomisableKeys.SlotsOrbitsD
/-! The one-slot sum Psi is below 2 ^ (-229). The square of a mean of |cos| is at most the mean of cos ^ 2, which is a Dirichlet kernel. -/
namespace EitherOrderSigning.ManyMessageSet.Slots
open DecisionTreeGames Classical Finset Real
theorem dirichlet (φ : ℝ) (n : ℕ) : 2 * sin φ * ∑ m ∈ range n, cos ((2 * m + 1) * φ) = sin (2 * n * φ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, show 2 * ((n + 1 : ℕ) : ℝ) * φ = (2 * n + 1) * φ + φ by push_cast; ring,
      show 2 * (n : ℝ) * φ = (2 * n + 1) * φ - φ by ring, sin_add, sin_sub]; ring
theorem sin_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : min (3 * t) (1 / 4 + 3 / 2 * t) ≤ sin (π * t) := by
  have p := pi_pos
  have c := strictConcaveOn_sin_Icc.concaveOn.2
  rcases le_total t (1 / 6) with h | h
  · have := c (x := 0) (y := π / 6) ⟨le_rfl, p.le⟩ ⟨by linarith, by linarith⟩ (a := 1 - 6 * t) (b := 6 * t) (by linarith) (by linarith) (by ring)
    simp only [smul_eq_mul, sin_zero, sin_pi_div_six] at this
    exact (min_le_left ..).trans (le_of_eq_of_le (by ring) (this.trans_eq (by congr 1; ring)))
  · have := c (x := π / 6) (y := π / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (a := 3 / 2 - 3 * t) (b := 3 * t - 1 / 2)
      (by linarith) (by linarith) (by ring)
    simp only [smul_eq_mul, sin_pi_div_two, sin_pi_div_six] at this
    exact (min_le_right ..).trans (le_of_eq_of_le (by ring) (this.trans_eq (by congr 1; ring)))
theorem fac_eq (r) : fac r = 2 ^ 20 + min (2 ^ 20) (q * 2 ^ 13 / min (12 * min r (q - r)) (q + 6 * min r (q - r)) + 1) := by
  have m : ∀ a b : ℕ, cond (Nat.ble a b) a b = min a b := fun a b => by
    rcases le_or_gt a b with h | h
    · rw [Nat.ble_eq_true_of_le h, min_eq_left h]; rfl
    · rw [Bool.eq_false_iff.2 fun e => h.not_ge (Nat.le_of_ble_eq_true e), min_eq_right h.le]; rfl
  simp only [fac, m]; rfl
noncomputable def ψ : AddChar Fq ℂ := ZMod.stdAddChar
theorem ψ_re (n : ℤ) : (ψ n).re = cos (2 * π * n / q) := by
  rw [ψ, ZMod.stdAddChar_coe, show (2 * π * Complex.I * n / q : ℂ) = (2 * π * n / q : ℝ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
/-- one coordinate; z = 2 x -/
theorem coordinate {x : Fq} (h : x ≠ 0) : avg (fun m : Fin 256 => |(ψ ((2 * m.val + 1) / 2 * x)).re|) ^ 2 ≤ fac (2 * x).val / 2 ^ 21 := by
  have two : (2 : Fq) ≠ 0 := by decide +kernel
  have sq : ∀ a : Fq, (ψ (a / 2)).re ^ 2 = (1 + (ψ a).re) / 2 := fun a => by
    obtain ⟨n, e⟩ := ZMod.intCast_surjective (a / 2)
    rw [show a = ((2 * n : ℤ) : Fq) by push_cast; rw [e]; field_simp, ψ_re, show ((2 * n : ℤ) : Fq) / 2 = n by push_cast; field_simp, ψ_re, cos_sq]
    push_cast; ring_nf
  set r := (2 * x).val with hr
  have r0 : 0 < r := (ZMod.val_pos).2 (mul_ne_zero two h)
  have r1 : r < q := ZMod.val_lt _
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * x.val = r + k * q := ⟨2 * x.val / q, by
    rw [hr, ZMod.val_mul, show (2 : Fq).val = 2 from rfl, Nat.mod_add_div']⟩
  let φ := 2 * π * x.val / q
  have D : avg (fun m : Fin 256 => (ψ ((2 * m.val + 1) * x)).re) = (∑ m ∈ range 256, cos ((2 * m + 1) * φ)) / 256 := by
    rw [avg, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range fun m => cos ((2 * m + 1) * φ)]
    refine congrArg (· / _) (sum_congr rfl fun m _ => ?_)
    rw [show (2 * m.val + 1) * x = (((2 * m.val + 1) * x.val : ℤ) : Fq) by simp, ψ_re]; congr 1; simp only [φ]; push_cast; ring
  have q0 : (0 : ℝ) < q := by norm_num
  set t := min r (q - r) with ht
  have s : |sin φ| = sin (π * (t / q)) := by
    have e : φ = π * (r / q) + k * π := by
      have : (2 * x.val : ℝ) = r + k * q := by exact_mod_cast hk
      simp only [φ]; field_simp; linarith
    have u : (r : ℝ) / q ≤ 1 := (div_le_one q0).2 (by exact_mod_cast r1.le)
    rw [e, sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_right pi_pos.le u))]
    rcases le_total r (q - r) with h | h
    · rw [ht, min_eq_left h]
    · rw [ht, min_eq_right h, Nat.cast_sub r1.le, ← sin_pi_sub]; congr 1; field_simp
  have t0 : 0 < t := lt_min r0 (by omega)
  have t1 : 2 * t ≤ q := by omega
  set M := min (12 * t) (q + 6 * t) with hM
  have M0 : 0 < M := lt_min (by omega) (by omega)
  have sg : (M : ℝ) / (4 * q) ≤ |sin φ| := by
    have t2 : (2 * t : ℝ) ≤ (q : ℕ) := by exact_mod_cast t1
    rw [s]; refine le_trans (le_of_eq ?_) (sin_ge (by positivity) ((div_le_iff₀ q0).2 (by norm_num at t2 ⊢; linarith)))
    rw [hM, Nat.cast_min, ← min_div_div_right (by positivity)]; push_cast; congr 1 <;> field_simp <;> ring
  have M1 : (0 : ℝ) < M := by exact_mod_cast M0
  have b1 : ∑ m ∈ range 256, cos ((2 * m + 1) * φ) ≤ 256 := (sum_le_card_nsmul _ _ 1 fun _ _ => cos_le_one _).trans_eq (by simp)
  have b2 : (∑ m ∈ range 256, cos ((2 * m + 1) * φ)) * M ≤ 2 * q := by
    have d := congrArg abs (dirichlet φ 256); rw [abs_mul, abs_mul, abs_two] at d
    have := abs_sin_le_one (2 * (256 : ℕ) * φ); rw [div_le_iff₀ (by positivity)] at sg
    nlinarith [le_abs_self (∑ m ∈ range 256, cos ((2 * m + 1) * φ)), abs_nonneg (∑ m ∈ range 256, cos ((2 * m + 1) * φ)), abs_nonneg (sin φ)]
  have b3 : (q * 2 ^ 13 : ℝ) < ((q * 2 ^ 13 / M : ℕ) + 1) * M := by exact_mod_cast (Nat.lt_div_mul_add M0).trans_eq (by ring)
  refine (avg_sq _).trans ?_
  simp only [sq_abs, div_mul_eq_mul_div, sq, div_eq_mul_inv _ (2 : ℝ), avg_mul, avg_add, avg_const, D]
  rw [fac_eq, ← ht, ← hM, Nat.cast_add, Nat.cast_min, Nat.cast_add, le_div_iff₀ (by positivity)]
  generalize ∑ m ∈ range 256, cos ((2 * m + 1) * φ) = S at *; generalize ((q * 2 ^ 13 / M : ℕ) : ℝ) = y at *
  have : S * 2 ^ 12 ≤ y + 1 := le_of_mul_le_mul_right (by nlinarith) M1
  push_cast; rcases le_total (1048576 : ℝ) (y + 1) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith
noncomputable def f (z : Fq) : ℝ := fac z.val / 2 ^ 20
theorem f_nonneg (z) : 0 ≤ f z := by unfold f; positivity
theorem f_neg (z) : f (-z) = f z := by
  by_cases h : z = 0; · rw [h, neg_zero]
  haveI : NeZero z := ⟨h⟩
  have := ZMod.val_lt z
  rw [f, f, ZMod.val_neg_of_ne_zero, fac_eq, fac_eq, Nat.sub_sub_self this.le, min_comm (q - z.val)]
noncomputable def H (z : Fq) : ℝ := ∏ j ∈ range 256, f (z * 1753 ^ j)
theorem f_period (z) (n k : ℕ) : f (z * 1753 ^ (n + 256 * k)) = f (z * 1753 ^ n) := by
  rw [pow_add, pow_mul, root_256]; rcases neg_one_pow_eq_or Fq k with e | e <;> simp [e, f_neg]
theorem H_slot (z s) : ∏ j : Fin 256, f (z * ω s ^ j.val) = H z := by
  let u := ZMod.unitOfCoprime (n := 256) (2 * s.val + 1) (Nat.Coprime.pow_right 8 ((Nat.coprime_two_right).2 ⟨_, rfl⟩))
  rw [H, ← Fin.prod_univ_eq_prod_range fun j => f (z * 1753 ^ j)]
  refine Eq.trans (prod_congr rfl fun (j : ZMod 256) _ => ?_) (Equiv.prod_comp u.mulLeft fun j : ZMod 256 => f (z * 1753 ^ j.val))
  show f (z * ω s ^ j.val) = _
  rw [ω, ← pow_mul, ← Nat.mod_add_div ((2 * s.val + 1) * j.val) 256, f_period]
  congr 3; rw [Units.mulLeft_apply, ZMod.val_mul, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_mul_mod]
theorem H_turn (z) (n : ℕ) : H (z * 1753 ^ n) = H z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, pow_succ, ← mul_assoc]; generalize z * 1753 ^ n = y
    rw [H, H, prod_range_succ, prod_range_succ' (fun j => f (y * 1753 ^ j)) 255, mul_assoc y, ← pow_succ', root_256, mul_neg_one, f_neg, pow_zero, mul_one]
    simp only [mul_assoc, ← pow_succ']
theorem H_le (z : ℕ) : H z ≤ orbit (z % q) 256 / 2 ^ 30 := by
  have : ∀ n, (∏ j ∈ range n, f (z * 1753 ^ j)) * 2 ^ 30 ≤ orbit (z % q) n := fun n => by
    induction n with
    | zero => norm_num [orbit]
    | succ n ih =>
      have e : orbit (z % q) (n + 1) = orbit (z % q) n * fac (z % q * (1753 ^ n % q) % q) / 2 ^ 20 + 1 := congrArg (· + 1) (Nat.shiftRight_eq_div_pow ..)
      have v : ((z : Fq) * 1753 ^ n).val = z % q * (1753 ^ n % q) % q := by
        rw [← Nat.mul_mod, ← ZMod.val_natCast]; push_cast; rfl
      rw [prod_range_succ, e, mul_right_comm, f, v]
      generalize fac _ = a at *; generalize orbit _ n = o at *
      have : (o * a : ℝ) < (o * a / 2 ^ 20 : ℕ) * 2 ^ 20 + 2 ^ 20 := by exact_mod_cast Nat.lt_div_mul_add (by norm_num)
      refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), Nat.cast_succ]; linarith
  exact (le_div_iff₀ (by positivity)).2 (this 256)
theorem ten_prim : IsPrimitiveRoot (10 : Fq) (q - 1) := by
  have c : ∀ e : ℕ, (10 : Fq) ^ e = 1 ↔ 10 ^ e % q = 1 := fun e => by
    rw [show (10 : Fq) ^ e = (10 ^ e : ℕ) by push_cast; rfl, ← Nat.cast_one (R := Fq), ZMod.natCast_eq_natCast_iff']; rfl
  have := orderOf_eq_of_pow_and_pow_div_prime (x := (10 : Fq)) (n := q - 1) (by norm_num) (ZMod.pow_card_sub_one_eq_one (by decide +kernel)) fun p pp d => by
    have k : ∀ p ∈ [2, 3, 11, 31], ¬ 10 ^ ((q - 1) / p) % q = 1 := by decide +kernel
    rw [Ne, c]; refine k p ?_
    rw [show q - 1 = 2 ^ 13 * (3 * (11 * 31)) by norm_num, pp.dvd_mul, pp.dvd_mul, pp.dvd_mul] at d
    rcases d with d | d | d | d
    · simp [(Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d)]
    all_goals simp [(Nat.prime_dvd_prime_iff_eq pp (by norm_num)).1 d]
  exact this ▸ IsPrimitiveRoot.orderOf _
theorem H_sum : ∑ z ∈ univ.erase (0 : Fq), H z ≤ 2 ^ 27 := by
  have a : ∑ z ∈ univ.erase (0 : Fq), H z = ∑ i ∈ range (q - 1), H (10 ^ i) := by
    refine (sum_nbij (fun i => (10 : Fq) ^ i) (fun i _ => mem_erase.2 ⟨pow_ne_zero _ (by decide +kernel), mem_univ _⟩)
      (fun i m j n e => ten_prim.pow_inj (mem_range.1 m) (mem_range.1 n) e) (fun z m => ?_) fun _ _ => rfl).symm
    haveI : NeZero (q - 1) := ⟨by norm_num⟩
    obtain ⟨i, l, e⟩ := ten_prim.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (mem_erase.1 m).1)
    exact ⟨i, mem_range.2 l, e⟩
  obtain ⟨c, -, e⟩ := root_prim.eq_pow_of_pow_eq_one (ξ := (10 : Fq) ^ 16368) (by rw [← pow_mul]; exact ten_prim.pow_eq_one)
  have b : ∀ n, ∑ i ∈ range (16368 * n), H (10 ^ i) = n * ∑ i ∈ range 16368, H (10 ^ i) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      exact congrArg _ (sum_congr rfl fun i _ => by rw [pow_add, pow_mul, ← e, ← pow_mul, mul_comm, H_turn])
  have o : ∀ k n, ∑ i ∈ range n, H (10 ^ (k + i)) ≤ orbits k n / 2 ^ 30 := fun k n => by
    induction n with
    | zero => simp [orbits]
    | succ n ih =>
      rw [sum_range_succ, show orbits k (n + 1) = orbits k n + orbit (10 ^ (k + n) % q) 256 from (rfl), Nat.cast_add, add_div]
      exact add_le_add ih (le_of_eq_of_le (by push_cast; rfl) (H_le (10 ^ (k + n))))
  have s : ∀ n, ∑ i ∈ range (1023 * n), H (10 ^ i) ≤ ∑ k ∈ range n, (orbits (1023 * k) 1023 : ℝ) / 2 ^ 30 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [mul_add, mul_one, sum_range_add, sum_range_succ _ n]; exact add_le_add ih (o _ _)
  have s := s 16
  rw [a, show q - 1 = 16368 * 512 by norm_num, b]
  have t : ∑ k ∈ range 16, (orbits (1023 * k) 1023 : ℝ) / 2 ^ 30 ≤ 2 ^ 18 := by
    simp only [sum_range_succ, sum_range_zero, Nat.reduceMul, orbits0, orbits1, orbits2, orbits3, orbits4,
      orbits5, orbits6, orbits7, orbits8, orbits9, orbits10, orbits11, orbits12, orbits13, orbits14, orbits15]
    norm_num
  exact (mul_le_mul_of_nonneg_left (s.trans t) (by norm_num)).trans (by norm_num)
/-- Psi ≤ 2 ^ (-229) -/
theorem psi (s : Fin 256) :
    ∑ y ∈ univ.erase (0 : Fq), ∏ j : Fin 256, avg (fun m : Fin 256 => |(ψ (y * ((2 * m.val + 1) / 2 * ω s ^ j.val))).re|) ^ 2 ≤ 1 / 2 ^ 229 := by
  have two : (2 : Fq) ≠ 0 := by decide +kernel
  have w : ∀ j, ω s ^ j ≠ 0 := fun j => pow_ne_zero _ (pow_ne_zero _ (by decide +kernel))
  refine (sum_le_sum (g := fun y => H (2 * y) / 2 ^ 256) fun y m => ?_).trans ?_
  · rw [← H_slot _ s, show (2 : ℝ) ^ 256 = ∏ _j : Fin 256, 2 by simp, ← prod_div_distrib fun j : Fin 256 => f (2 * y * ω s ^ j.val)]
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => ?_
    simp only [mul_left_comm y]
    exact (coordinate (mul_ne_zero (mem_erase.1 m).1 (w j))).trans_eq (by rw [f, mul_assoc]; ring)
  · rw [← sum_div, sum_nbij (t := univ.erase 0) (g := H) (2 * ·) (fun y m => by simpa [two] using m) (fun _ _ _ _ => mul_left_cancel₀ two)
      (fun z m => ⟨z / 2, by simpa [two] using m, mul_div_cancel₀ _ two⟩) fun _ _ => rfl]
    exact (div_le_div_of_nonneg_right H_sum (by positivity)).trans_eq (by norm_num)
end EitherOrderSigning.ManyMessageSet.Slots
#print axioms EitherOrderSigning.ManyMessageSet.Slots.psi
