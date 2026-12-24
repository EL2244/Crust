import Cost.Proof.Leak.Pick
/-! # Draws at a centre, and around 0 -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Common.Gauss Real
open scoped ENNReal
variable {a d : ℕ}
theorem window_bounds (hd : 0 < d) : 28 * √(a / d) ≤ window a d ∧ (window a d : ℝ) ≤ 28 * √(a / d) + 30 := by
  have q := div_lower a d hd
  have lo : (Nat.sqrt (a / d) : ℝ) ≤ √(a / d) :=
    Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' (a / d)) q.2)
  have hi : √(a / d) ≤ Nat.sqrt (a / d) + 1 := by
    have : ((a / d : ℕ) : ℝ) + 1 ≤ (Nat.sqrt (a / d) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' (a / d)
    exact Real.sqrt_le_iff.2 ⟨by positivity, by linarith [q.1]⟩
  unfold window; push_cast; constructor <;> linarith
theorem width_ge (hd : 0 < d) {k : ℕ} (h : k ^ 2 * d ≤ a) : (k : ℝ) ≤ √(a / d) :=
  Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by exact_mod_cast hd)]; exact_mod_cast h)
theorem window_le (hd : 0 < d) {k : ℕ} (h : a ≤ k ^ 2 * d) : window a d ≤ 28 * k + 30 := by
  have : Nat.sqrt (a / d) ≤ k := by
    rw [← Nat.sqrt_eq' k]; exact Nat.sqrt_le_sqrt (Nat.div_le_of_le_mul (by rwa [mul_comm]))
  unfold window; omega
/-- The routine at a quotient. -/
theorem exp_at {N : ℕ} {t : ℝ} (ha : 0 < a) (e : (N : ℝ) / a = 2 ^ 640 * t) (h0 : 0 ≤ t) (h : t ≤ 1024) :
    |(expNeg (N / a) : ℝ) - 2 ^ 640 * exp (-t)| ≤ 2 ^ 25 := by
  have q := div_lower N a ha
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ 640 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have x : N / a ≤ 2 ^ 650 := by
    have : ((N / a : ℕ) : ℝ) ≤ ((2 ^ 650 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 650 = 2 ^ 640 * 1024 by norm_num]; exact q.2.trans (e ▸ by gcongr)
    exact_mod_cast this
  have n := (expNeg_near (N / a)).2 x
  have lip := mul_le_mul_of_nonneg_left (exp_lip (a := (N / a : ℕ) / S) (b := t) (by positivity) h0) S0.le
  rw [← hS] at n e ⊢
  have gap : S * |((N / a : ℕ) : ℝ) / S - t| ≤ 1 := by
    rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, mul_sub, mul_div_cancel₀ _ S0.ne', ← e, abs_le]; constructor <;> linarith [q.1, q.2]
  have t' := lip.trans gap
  rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, mul_sub] at t'
  exact (abs_sub_le _ _ _).trans ((add_le_add n t').trans (by norm_num))
theorem base_length (T : ℕ) : (base a d T).length = 2 * T + 1 := by simp [base]
theorem base_getD {T i : ℕ} (hi : i < 2 * T + 1) : (base a d T).getD i 0 = expNeg ((i - T + (T - i)) ^ 2 * d * 2 ^ 639 / a) := by
  rw [List.getD_eq_getElem _ _ (by rwa [base_length])]; simp only [base, List.getElem_map, List.getElem_range]
theorem base_near (hd : 0 < d) (h4 : 4 * d ≤ a) {i : ℕ} (hi : i < 2 * window a d + 1) :
    |((base a d (window a d)).getD i 0 : ℝ) - 2 ^ 640 * rho √(a / d) ((i : ℝ) - window a d)| ≤ 2 ^ 25 := by
  have w := (window_bounds (a := a) hd).2
  have σ2 : (2 : ℝ) ≤ √(a / d) := by exact_mod_cast width_ge (k := 2) hd h4
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have a0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have sq : √((a : ℝ) / d) ^ 2 = a / d := Real.sq_sqrt (by positivity)
  generalize window a d = T at *
  have z : (((i - T + (T - i) : ℕ) : ℝ)) ^ 2 = ((i : ℝ) - T) ^ 2 := by
    rcases le_total i T with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  rw [base_getD hi, rho, neg_div]
  refine exp_at (by omega) ?_ (by positivity) ?_
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, z, sq, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 640 = 2 ^ 639 * 2 by rw [← pow_succ]]
    generalize (2 : ℝ) ^ 639 = P; field_simp
  · have i1 : (i : ℝ) ≤ 2 * T := by exact_mod_cast (show i ≤ 2 * T by omega)
    have : ((i : ℝ) - T) ^ 2 ≤ (43 * √(a / d)) ^ 2 := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith)
    rw [div_le_iff₀ (by positivity)]; nlinarith
theorem mul_near {x y : ℕ} {S p q e e' : ℝ} (hS : S = 2 ^ 640) (hx : x ≤ 2 ^ 640) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (h : |(x : ℝ) - S * p| ≤ e) (h' : |(y : ℝ) - S * q| ≤ e') : |((x * y / 2 ^ 640 : ℕ) : ℝ) - S * (p * q)| ≤ e + e' + 1 := by
  have S0 : 0 < S := by rw [hS]; positivity
  have dv := div_lower (x * y) (2 ^ 640) (by positivity)
  rw [cast640, ← hS, Nat.cast_mul] at dv
  have x1 : (x : ℝ) / S ≤ 1 := by rw [div_le_one S0, hS, ← cast640]; exact_mod_cast hx
  have x0 : 0 ≤ (x : ℝ) / S := by positivity
  have key : |(x : ℝ) * y / S - S * (p * q)| ≤ e + e' := by
    rw [show (x : ℝ) * y / S - S * (p * q) = (x - S * p) * q + x / S * (y - S * q) by field_simp; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg q0]; nlinarith [abs_nonneg ((x : ℝ) - S * p)]
    · rw [abs_mul, abs_of_nonneg x0]; nlinarith [abs_nonneg ((y : ℝ) - S * q)]
  rw [abs_le] at key ⊢
  constructor <;> linarith [dv.1, dv.2]
theorem tilted_near {F : ℕ} {S φ E : ℝ} (hS : S = 2 ^ 640) (hF : F ≤ 2 ^ 640) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) (h : |(F : ℝ) - S * φ| ≤ E) :
    ∀ (l : List ℕ) (β : ℕ → ℝ), (∀ w ∈ l, w ≤ 2 ^ 640) → (∀ i < l.length, |(l.getD i 0 : ℝ) - S * β i| ≤ E) →
    (tilted F l).1.length = l.length ∧ (tilted F l).2 ≤ 2 ^ 640 ∧ |((tilted F l).2 : ℝ) - S * φ ^ l.length| ≤ l.length * (E + 1) ∧
      ∀ i < l.length, |((tilted F l).1.getD i 0 : ℝ) - S * (β i * φ ^ (l.length - 1 - i))| ≤ l.length * (E + 1)
  | [], _, _, _ => ⟨rfl, le_rfl, by change |((2 ^ 640 : ℕ) : ℝ) - _| ≤ _; rw [cast640, hS]; simp, nofun⟩
  | w :: l, β, le, near => by
    obtain ⟨a₁, a₂, a₃, a₄⟩ := tilted_near hS hF φ0 φ1 h l (fun i => β (i + 1)) (fun x hx => le x (List.mem_cons_of_mem _ hx))
      fun i hi => near (i + 1) (Nat.succ_lt_succ hi)
    have E0 : 0 ≤ E := (abs_nonneg _).trans h
    refine ⟨congrArg (· + 1) a₁, Nat.div_le_of_le_mul (Nat.mul_le_mul a₂ hF), ?_, fun i hi => ?_⟩
    · refine (pow_succ φ l.length ▸ mul_near hS a₂ φ0 φ1 a₃ h :).trans (le_of_eq ?_)
      rw [List.length_cons]; push_cast; ring
    · rw [List.length_cons]; push_cast
      cases i with
      | zero => exact (mul_near hS (le w List.mem_cons_self) (by positivity) (pow_le_one₀ φ0 φ1) (near 0 hi) a₃).trans (by linarith)
      | succ i =>
        have := a₄ i (Nat.lt_of_succ_lt_succ hi)
        rw [show l.length - (i + 1) = l.length - 1 - i by omega]
        exact le_trans this (by linarith)
theorem movedNear : MovedNear := fun a d u hd h4 hi hu => by
  intro T l
  have w := window_bounds (a := a) hd
  have T1 : T ≤ 3614 := window_le (k := 128) hd hi
  have σ2 : (2 : ℝ) ≤ √(a / d) := by exact_mod_cast width_ge (k := 2) hd h4
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have a0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have sq : √((a : ℝ) / d) ^ 2 = a / d := Real.sq_sqrt (by positivity)
  obtain ⟨υ, hυ⟩ : ∃ υ : ℝ, υ = u / 2 ^ 512 := ⟨_, rfl⟩
  have υ0 : 0 ≤ υ := by rw [hυ]; positivity
  have υ1 : υ ≤ 1 := by rw [hυ, div_le_one (by positivity)]; exact_mod_cast hu.le
  have F := exp_at (N := u * d * 2 ^ 128) (a := a) (t := υ / √(a / d) ^ 2) (by omega) (by
    rw [sq, hυ, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 640 = 2 ^ 128 * 2 ^ 512 by rw [← pow_add]]
    generalize (2 : ℝ) ^ 128 = P; have : (2 : ℝ) ^ 512 ≠ 0 := by positivity
    generalize (2 : ℝ) ^ 512 = Q at *; field_simp) (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith)
  rw [← hυ]
  change _ ∧ _ ≤ (T : ℝ) ∧ _ at *
  change (28 * √(a / d) ≤ (T : ℝ)) ∧ (T : ℝ) ≤ _ at w
  have B := fun i (hi : i < 2 * T + 1) => base_near hd h4 hi
  generalize √((a : ℝ) / d) = σ at *
  obtain ⟨t₁, -, -, t₂⟩ := tilted_near rfl (expNeg_near _).1 (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) F (base a d T)
    (fun i => rho σ ((i : ℝ) - T)) (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact (expNeg_near _).1)
    fun i hi => B i (base_length (a := a) (d := d) T ▸ hi)
  rw [base_length] at t₁ t₂
  have T2 : 56 ≤ (T : ℝ) := by linarith [w.1]
  refine ⟨t₁, w.1, T1, 2 ^ 640 * exp (υ ^ 2 / (2 * σ ^ 2) - T * υ / σ ^ 2), ?_, ?_, fun i hi => ?_⟩
  · have l2 := Real.log_two_gt_d9
    have : -(32 * log 2) ≤ υ ^ 2 / (2 * σ ^ 2) - T * υ / σ ^ 2 := by
      have : (T : ℝ) * υ / σ ^ 2 ≤ 22 := by rw [div_le_iff₀ (by positivity)]; nlinarith [w.2]
      have : 0 ≤ υ ^ 2 / (2 * σ ^ 2) := by positivity
      linarith
    have e : exp (-(32 * log 2)) = 1 / 2 ^ 32 := by
      rw [exp_neg, show (32 : ℝ) = (32 : ℕ) by norm_num, exp_nat_mul, exp_log two_pos, one_div]
    calc (2 : ℝ) ^ 608 = 2 ^ 640 * exp (-(32 * log 2)) := by rw [e]; norm_num
      _ ≤ _ := by gcongr
  · refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
    have : υ ^ 2 ≤ 2 * (T * υ) := by nlinarith
    nlinarith [sq_nonneg σ]
  · have e : rho σ ((i : ℝ) - T) * exp (-(υ / σ ^ 2)) ^ (2 * T + 1 - 1 - i) = exp (υ ^ 2 / (2 * σ ^ 2) - T * υ / σ ^ 2) * rho σ ((i : ℝ) - T - υ) := by
      rw [← exp_nat_mul, rho, rho, ← exp_add, ← exp_add, show 2 * T + 1 - 1 - i = 2 * T - i by omega, Nat.cast_sub (by omega)]
      congr 1; push_cast; field_simp; ring
    have := t₂ i hi
    rw [e, ← mul_assoc] at this
    refine this.trans ?_
    have : ((2 * T + 1 : ℕ) : ℝ) ≤ 7229 := Nat.cast_le.2 (show 2 * T + 1 ≤ 7229 by omega)
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
theorem split_centre (x : ℤ) : (((x % 2 ^ 512).toNat : ℕ) : ℝ) / 2 ^ 512 + ((x / 2 ^ 512 : ℤ) : ℝ) = (x : ℝ) / 2 ^ 512 := by
  have p : (0 : ℤ) < 2 ^ 512 := by positivity
  have e : (((x % 2 ^ 512).toNat : ℕ) : ℤ) + 2 ^ 512 * (x / 2 ^ 512) = x := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x p.ne')]; exact Int.emod_add_mul_ediv x _
  have e' := congrArg (Int.cast : ℤ → ℝ) e
  rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] at e'
  rw [← e']; have : (2 : ℝ) ^ 512 ≠ 0 := by positivity
  generalize (2 : ℝ) ^ 512 = Q at *; field_simp
theorem frac_lt (x : ℤ) : (x % 2 ^ 512).toNat < 2 ^ 512 := by
  have p : (0 : ℤ) < 2 ^ 512 := by positivity
  rw [Int.toNat_lt (Int.emod_nonneg x p.ne')]; exact_mod_cast Int.emod_lt_of_pos x p
theorem drawNear : DrawNear := fun a d x hd h4 hi => by
  obtain ⟨l₁, l₂, l₃, K, K₁, -, near⟩ := movedNear a d _ hd h4 hi (frac_lt x)
  have σ2 : (2 : ℝ) ≤ √(a / d) := by exact_mod_cast width_ge (k := 2) hd h4
  have u1 : |(((x % 2 ^ 512).toNat : ℕ) : ℝ) / 2 ^ 512| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; exact_mod_cast (frac_lt x).le
  have n := near_weights σ2 u1 l₂ l₁ (le_trans (by norm_num) K₁) (by positivity) near
  have e : drawAt a d (window a d) (base a d (window a d)) x =
      (centred (window a d) (moved a d (base a d (window a d)) (x % 2 ^ 512).toNat)).map (· + x / 2 ^ 512) := by
    rw [centred, PMF.map_comp]; rfl
  rw [e, ← split_centre x, ← gauss_map_add (by linarith)]
  refine (statDist_map _ _ _).trans (n.trans ?_)
  have : (window a d : ℝ) ≤ 3614 := by exact_mod_cast l₃
  have : 4 * (2 * (window a d : ℝ) + 1) * 2 ^ 40 / K ≤ 4 * (2 * 3614 + 1) * 2 ^ 40 / 2 ^ 608 := by gcongr
  refine (add_le_add le_rfl this).trans (by norm_num)
theorem centred_near (hd : 0 < d) (h4 : 4 * d ≤ a) (hi : a ≤ 2 ^ 18 * d) :
    statDist (gauss √(a / d)) (centred (window a d) (base a d (window a d))) ≤ 1 / 2 ^ 563 := by
  have σ2 : (2 : ℝ) ≤ √(a / d) := by exact_mod_cast width_ge (k := 2) hd h4
  have n := near_weights (u := 0) (K := 2 ^ 640) (ε := 2 ^ 25) σ2 (by simp) (window_bounds hd).1 (base_length _) (by norm_num) (by positivity)
    fun i hi => by rw [sub_zero]; exact base_near hd h4 hi
  have : (window a d : ℝ) ≤ 14366 := by exact_mod_cast window_le (k := 512) hd hi
  have : 4 * (2 * (window a d : ℝ) + 1) * 2 ^ 25 / 2 ^ 640 ≤ 4 * (2 * 14366 + 1) * 2 ^ 25 / 2 ^ 640 := by gcongr
  exact n.trans ((add_le_add le_rfl this).trans (by norm_num))
end Cost.Leak
