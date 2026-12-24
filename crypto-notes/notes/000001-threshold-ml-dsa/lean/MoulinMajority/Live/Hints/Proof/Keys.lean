import MoulinMajority.Live.Hints.Plan
import Common.LowBits.Proof.Keys
/-! # Nearly all keys have a low part of nearly the mean length

A short polynomial vanishes at a given root of X^256 + 1 with chance at most 1/81, since two coefficients are fixed by the
others. So all roots are live for nearly all s₁, and then A s₁ + s₂ is uniform. Chernoff's bound does the rest. -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Classical Finset Common Common.LowBits Common.Regularity Common.Regularity.Ring Common.Regularity.Slots
open scoped BigOperators ENNReal
namespace Key
attribute [local irreducible] Regularity.ideal

/-- 96 D^4 times a polynomial bound on exp(j² / D), for D = 37,000,000. -/
def weightNum (j : ℕ) : ℕ :=
  96 * 37000000 ^ 4 + 96 * 37000000 ^ 3 * j ^ 2 + 48 * 37000000 ^ 2 * j ^ 4 + 16 * 37000000 * j ^ 6 + 5 * j ^ 8
theorem sum_weightNum : 1000000 * ∑ r ∈ range 8192, weightNum (fold r) ≤ 1174172 * 8192 * (96 * 37000000 ^ 4) := by
  decide +kernel
def lift (m : ℤ) : ℝ := Real.exp ((m : ℝ) ^ 2 / 37000000)
theorem lift_le_weight {j : ℕ} (h : j ≤ 4096) :
    Real.exp ((j : ℝ) ^ 2 / 37000000) ≤ weightNum j / (96 * 37000000 ^ 4) := by
  have hj : (j : ℝ) ≤ 4096 := by exact_mod_cast h
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine (Real.exp_bound' (by positivity) ((div_le_one (by norm_num)).2 (by nlinarith)) (n := 4) (by norm_num)).trans_eq ?_
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, weightNum]
  push_cast
  field_simp
  ring
theorem lift_modpm (n : ℕ) : lift (modpm n 8192) = Real.exp ((fold (n % 8192) : ℝ) ^ 2 / 37000000) := by
  have : (modpm n 8192) ^ 2 = (fold (n % 8192) : ℤ) ^ 2 := by
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    unfold modpm LowBits.fold
    split_ifs <;> omega
  rw [lift, show ((modpm n 8192 : ℤ) : ℝ) ^ 2 = (fold (n % 8192) : ℝ) ^ 2 by exact_mod_cast this]
theorem mean_lift : 𝔼 x : Fq, lift (modpm x.val 8192) ≤ 1.174172 := by
  have one : ∑ r ∈ range 8192, Real.exp ((fold r : ℝ) ^ 2 / 37000000) ≤ 1.174172 * 8192 := by
    refine (sum_le_sum fun r hr => lift_le_weight (j := fold r) ?_).trans ?_
    · have := mem_range.1 hr
      unfold LowBits.fold
      split_ifs <;> omega
    · have : (1000000 : ℝ) * ∑ r ∈ range 8192, (weightNum (fold r) : ℝ) ≤ 1174172 * 8192 * (96 * 37000000 ^ 4) := by
        exact_mod_cast sum_weightNum
      rw [← sum_div, div_le_iff₀ (by positivity)]
      linarith
  have all : ∑ x : Fq, lift (modpm x.val 8192) = ∑ n ∈ range (8192 * 1023 + 1), lift (modpm n 8192) := by
    refine sum_nbij ZMod.val (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun x _ y _ h => ZMod.val_injective q h)
      (fun n hn => ⟨(n : Fq), by simp, ZMod.val_cast_of_lt (mem_range.1 hn)⟩) fun _ _ => rfl
  rw [expect_eq_sum_div_card, card_univ, ZMod.card, all, sum_range_succ]
  simp only [lift_modpm]
  rw [sum_periodic fun r => Real.exp ((fold r : ℝ) ^ 2 / 37000000), div_le_iff₀ (by norm_num [q])]
  generalize ∑ r ∈ range 8192, Real.exp ((fold r : ℝ) ^ 2 / 37000000) = S at one
  norm_num [LowBits.fold, q]
  linarith
theorem mean_shift (b : Fq) : 𝔼 x : Fq, lift (modpm (x + b).val 8192) ≤ 1.174172 :=
  (expect_shift (fun x : Fq => lift (modpm x.val 8192)) b).trans_le mean_lift

/-- The product of a row with v. -/
def whole (v : Vec 5 Fq) : (Fin 5 → Fin 256 → Fq) →+ (Fin 256 → Fq) :=
  AddMonoidHom.mk' (fun c e => ∑ j, ringMul (c j) v j e) fun c c' => by
    funext e
    simp only [Pi.add_apply, ringMul_left_add, sum_add_distrib]
theorem whole_apply (v : Vec 5 Fq) (c : Fin 5 → Fin 256 → Fq) (e : Fin 256) : whole v c e = ∑ j, ringMul (c j) v j e := rfl
theorem expect_whole {v : Vec 5 Fq} (hv : ∀ i, i ∈ alive v) (φ : Fin 256 → Fq → ℝ) :
    𝔼 c, ∏ e, φ e (whole v c e) = ∏ e, 𝔼 x, φ e x := by
  rw [← expect_prod_pi]
  refine expect_onto (whole v) (fun w => ?_) fun w => ∏ e, φ e (w e)
  have m : ∀ i ∉ alive v, ev (rt i) w = 0 := fun i hi => absurd (hv i) hi
  obtain ⟨c, h⟩ := reach v (mem_ideal.2 m)
  exact ⟨c, h⟩
theorem exp_energy (t : Vec 6 Fq) : Real.exp (energy (low t) / 37000000) =
    ∏ r : Fin 6, ∏ e : Fin 256, lift (low t (finProdFinEquiv (r, e))) := by
  rw [← Fintype.prod_prod_type' fun r e => lift (low t (finProdFinEquiv (r, e))),
    finProdFinEquiv.prod_comp fun k => lift (low t k), energy, Int.cast_sum, sum_div, Real.exp_sum]
  simp only [lift, Int.cast_pow]
theorem low_image (A : Mat) (s : Pair) (r : Fin 6) (e : Fin 256) : low (image A s) (finProdFinEquiv (r, e)) =
    modpm (whole (modq s.1) (A r) e + modq s.2 (finProdFinEquiv (r, e))).val 8192 := by
  simp only [low_form, Common.image, Pi.add_apply, Mat.app, divNat_pair, modNat_pair, whole_apply]
theorem moment {s : Pair} (hs : ∀ i, i ∈ alive (modq s.1)) :
    𝔼 A : Mat, Real.exp (energy (low (image A s)) / 37000000) ≤ (1.174172 ^ 256) ^ 6 := by
  have pos (m : ℤ) : 0 ≤ lift m := (Real.exp_pos _).le
  simp only [exp_energy, low_image]
  refine (expect_prod_pi fun (r : Fin 6) (c : Fin 5 → Fin 256 → Fq) => ∏ e : Fin 256, lift (modpm
    (whole (modq s.1) c e + modq s.2 (finProdFinEquiv (r, e))).val 8192)).trans_le ?_
  refine (prod_le_prod₀ (fun r _ => expect_nonneg fun _ _ => prod_nonneg fun _ _ => pos _) fun r _ => ?_).trans_eq (Fin.prod_const 6 _)
  rw [expect_whole hs fun e x => lift (modpm (x + modq s.2 (finProdFinEquiv (r, e))).val 8192)]
  exact (prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => pos _) fun _ _ => mean_shift _).trans_eq (Fin.prod_const 256 _)
theorem numbers : ((1.174172 : ℝ) ^ 256) ^ 6 / Real.exp (9671000000 / 37000000) ≤ 0.845 / 2 ^ 21 := by
  have h1 : (1.174172 : ℝ) ≤ Real.exp 0.1605633 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have h2 : (2 : ℝ) ^ 21 ≤ Real.exp (21 * 0.6931471808) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ 21 by positivity), Real.log_pow, Real.exp_le_exp]
    push_cast
    linarith [Real.log_two_lt_d9]
  have h3 : ((1.174172 : ℝ) ^ 256) ^ 6 ≤ Real.exp (1536 * 0.1605633) := by
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h1 256) 6).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h4 : (1.19 : ℝ) ≤ Real.exp 0.19 := by linarith [Real.add_one_le_exp (0.19 : ℝ)]
  have h5 : Real.exp (1536 * 0.1605633) * Real.exp (21 * 0.6931471808) * Real.exp 0.19 ≤ Real.exp (9671000000 / 37000000) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    norm_num
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have h6 := mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le
  have h7 : 0 < Real.exp (1536 * 0.1605633) * Real.exp (21 * 0.6931471808) := by positivity
  generalize Real.exp (1536 * 0.1605633) * Real.exp (21 * 0.6931471808) = x at h5 h6 h7
  generalize ((1.174172 : ℝ) ^ 256) ^ 6 * 2 ^ 21 = y at h6 ⊢
  nlinarith
theorem heavy_le {s : Pair} (hs : ∀ i, i ∈ alive (modq s.1)) :
    chance (unif Mat) (fun A => ¬ Light A s) ≤ 0.845 / 2 ^ 21 := by
  rw [chance_unif]
  refine le_trans ?_ ((div_le_div_of_nonneg_right (moment hs) (Real.exp_pos _).le).trans numbers)
  rw [expect_div]
  refine expect_le_expect fun A _ => ?_
  split_ifs with h
  · positivity
  · have : (9671000000 : ℝ) ≤ energy (low (image A s)) := by
      rw [energy, Int.cast_sum]
      simp only [Int.cast_pow]
      exact (not_le.1 h).le
    rw [one_le_div (Real.exp_pos _), Real.exp_le_exp]
    exact div_le_div_of_nonneg_right this (by norm_num)

theorem small_pair : ∀ d d' e e' : Fin 9, (digit d - digit d') ^ 256 + (digit e - digit e') ^ 256 = 0 → d = d' ∧ e = e' := by
  decide +kernel
/-- A short polynomial vanishes at a given root with chance at most 1/81. -/
theorem vanish_le (i : Fin 256) : chance (unif (Fin 256 → Fin 9)) (fun p => ev (rt i) (fun e => digit (p e)) = 0) ≤ 1 / 81 := by
  refine (chance_le_of_inj _ (fun p (e : Fin 254) => p ⟨e + 2, by omega⟩) fun p p' hp hp' h => ?_).trans_eq ?_
  · have rest (k : Fin 256) (hk : 2 ≤ k.val) : p k = p' k := by
      have := congrFun h ⟨k - 2, by omega⟩
      simpa only [show (k : ℕ) - 2 + 2 = k by omega] using this
    have z : ev (rt i) ((fun e => digit (p e)) - fun e => digit (p' e)) = 0 := by rw [ev_sub, hp, hp', sub_zero]
    rw [ev, Fin.sum_univ_succ, Fin.sum_univ_succ, sum_eq_zero fun k _ => by
      rw [Pi.sub_apply, rest k.succ.succ (by simp), sub_self, zero_mul]] at z
    simp only [Pi.sub_apply, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, zero_add, pow_one, add_zero] at z
    have e : (digit (p 0) - digit (p' 0)) ^ 256 + (digit (p (Fin.succ 0)) - digit (p' (Fin.succ 0))) ^ 256 = 0 := by
      rw [eq_neg_of_add_eq_zero_left z, Even.neg_pow (by decide), mul_pow, rt_pow, mul_neg_one, neg_add_cancel]
    obtain ⟨e0, e1⟩ := small_pair _ _ _ _ e
    funext k
    rcases Nat.lt_or_ge k.val 2 with hk | hk
    · obtain rfl | rfl : k = 0 ∨ k = Fin.succ 0 := by
        rcases k with ⟨_ | _ | _, _⟩
        exacts [.inl rfl, .inr rfl, by simp at hk]
      exacts [e0, e1]
    · exact rest k hk
  · rw [card_pi, card_pi, Fintype.card_fin]
    norm_num
theorem dead_le : chance (unif (Vec 5 (Fin 9))) (fun v => ¬ ∀ i, i ∈ alive (modq fun j => ((v j).val - 4 : ℤ))) ≤ 256 / 81 ^ 5 := by
  refine le_trans (chance_mono fun v _ h => ?_) ((chance_exists_le _ fun (i : Fin 256) (v : Vec 5 (Fin 9)) =>
    ∀ j, ev (rt i) (fun e => digit (v (finProdFinEquiv (j, e)))) = 0).trans ((sum_le_card_nsmul _ _ ((1 / 81 : ℝ) ^ 5) fun i _ => ?_).trans ?_))
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine ⟨i, fun j => ?_⟩
    have := not_not.1 (not_exists.1 (mt mem_alive.2 hi) j)
    refine Eq.trans (congrArg _ (funext fun e => ?_)) this
    simp only [digit, elt, modq]
    congr 1
  · exact (chance_elts (m := 5) (n := 256) fun p : Fin 256 → Fin 9 => ev (rt i) (fun e => digit (p e)) = 0).trans_le
      (pow_le_pow_left₀ (chance_nonneg _ _) (vanish_le i) 5)
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
theorem mean_chance {α : Type} (p : PMF α) (E : α → Prop) : mean p (fun a => ind (E a)) = .ofReal (chance p E) := by
  rw [mean_ind, ofReal_chance]
end Key
open Key

theorem keys : Keys := by
  let Dead (v : Vec 5 (Fin 9)) : Prop := ¬ ∀ i, i ∈ alive (modq fun j => ((v j).val - 4 : ℤ))
  have one (v : Vec 5 (Fin 9)) (u : Vec 6 (Fin 9)) : mean (unif Mat) (fun A => ind ¬ Light A (Moulin.Proof.keyOf (v, u))) ≤
      ind (Dead v) + .ofReal (0.845 / 2 ^ 21) := by
    by_cases h : Dead v
    · rw [ind_pos h]; exact le_add_right (mean_ind_le_one _ _)
    · rw [Key.mean_chance]
      exact le_add_left (ENNReal.ofReal_le_ofReal (Key.heavy_le (s := Moulin.Proof.keyOf (v, u)) (not_not.1 h)))
  rw [Keys, mean_comm, Moulin.Proof.keyLaw, mean_map, mean_unif_prod]
  refine (mean_mono _ fun v _ => mean_le _ fun u _ => one v u).trans ?_
  rw [mean_add_const, Key.mean_chance]
  refine (add_le_add (ENNReal.ofReal_le_ofReal Key.dead_le) le_rfl).trans ?_
  have e : (1 / 2 ^ 21 : ℝ≥0∞) = .ofReal (1 / 2 ^ 21) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end MoulinMajority.Live.Hints
