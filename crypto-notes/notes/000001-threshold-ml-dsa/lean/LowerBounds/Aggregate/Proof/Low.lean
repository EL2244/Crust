import LowerBounds.Aggregate.Proof.Slots
import Common.Tools.ChallengeUniform
import Common.Tools.ChallengeTie
/-! # The length of t₀, and the mean length of c t₀ -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common Common.Regularity
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 2000
attribute [local irreducible] Challenge.ball

/-- The squared length of `t₀` in units of `4096²`. -/
def lowLen (t : Vec 6 Fq) : ℝ := ∑ i, ((low t i : ℝ) / 4096) ^ 2

/-- The size of the centred remainder modulo 8192. -/
def dist0 (j : ℕ) : ℕ := if j % 8192 ≤ 4096 then j % 8192 else 8192 - j % 8192

theorem modpm_sq (n : ℕ) : (modpm n 8192 : ℝ) ^ 2 = (dist0 n : ℝ) ^ 2 := by
  have : (modpm n 8192) ^ 2 = (dist0 n : ℤ) ^ 2 := by
    unfold modpm dist0
    split_ifs <;> first | omega | (rw [sq_eq_sq_iff_eq_or_eq_neg]; omega)
  exact_mod_cast this

theorem sum_period (g : ℕ → ℝ) (m : ℕ) : ∑ j ∈ range (m * 8192), g (dist0 j) = m * ∑ j ∈ range 8192, g (dist0 j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have : ∀ j, dist0 (m * 8192 + j) = dist0 j := fun j => by simp only [dist0, Nat.mul_add_mod_self_right]
    simp only [this]; push_cast; ring

/-- The sum of the `k`-th powers over one period. -/
def mom (k : ℕ) : ℕ := ∑ j ∈ range 8192, dist0 j ^ k
theorem moments : mom 2 ≤ 45812985856 ∧ mom 4 ≤ 461168647655723008 ∧ mom 6 ≤ 5526530848389290463232000 := by
  decide +kernel
theorem mom_eq (k : ℕ) : ∑ j ∈ range 8192, (dist0 j : ℝ) ^ k = mom k := by
  rw [mom, Nat.cast_sum]; exact sum_congr rfl fun j _ => (Nat.cast_pow _ _).symm
attribute [irreducible] mom

/-- A polynomial bound on `exp(0.7 (d / 4096)²)`. -/
def poly (d : ℕ) : ℝ := 1 + 7 / 10 / 4096 ^ 2 * (d : ℝ) ^ 2 + 49 / 200 / 4096 ^ 4 * (d : ℝ) ^ 4 + 343 / 4500 / 4096 ^ 6 * (d : ℝ) ^ 6

theorem exp_le_poly {d : ℕ} (hd : d ≤ 4096) : Real.exp (7 / 10 * ((d : ℝ) ^ 2 / 4096 ^ 2)) ≤ poly d := by
  have h2 : (d : ℝ) ^ 2 ≤ 4096 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd) 2
  refine (Real.exp_bound' (by positivity) (by rw [← mul_div_assoc, div_le_one (by norm_num)]; linarith)
    (n := 3) (by norm_num)).trans (le_of_eq ?_)
  simp only [poly, sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring

theorem sum_poly : ∑ j ∈ range 8192, poly (dist0 j) = 8192 + 7 / 10 / 4096 ^ 2 * (mom 2 : ℝ) +
    49 / 200 / 4096 ^ 4 * (mom 4 : ℝ) + 343 / 4500 / 4096 ^ 6 * (mom 6 : ℝ) := by
  simp only [poly, sum_add_distrib, ← mul_sum, mom_eq]
  rw [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_ofNat]

theorem sum_zmod (n : ℕ) [NeZero n] (f : ℕ → ℝ) : ∑ r : ZMod n, f r.val = ∑ j ∈ range n, f j :=
  sum_nbij' (fun r => r.val) (fun j => (j : ZMod n)) (fun r _ => mem_range.2 (ZMod.val_lt r)) (fun _ _ => mem_univ _)
    (fun r _ => ZMod.natCast_zmod_val r) (fun _ hj => ZMod.val_cast_of_lt (mem_range.1 hj)) fun _ _ => rfl

theorem Ex_dist0 (g : ℕ → ℝ) : (Ex fun r : Fq => g (dist0 r.val)) = (1023 * ∑ j ∈ range 8192, g (dist0 j) + g 0) / 8380417 := by
  have e : range q = range (1023 * 8192 + 1) := congrArg range (by norm_num [q])
  have z : dist0 (1023 * 8192) = 0 := by norm_num [dist0]
  rw [Ex, sum_zmod q fun j => g (dist0 j), e, sum_range_succ, sum_period, ZMod.card, z]
  norm_num [q]

theorem poly_num : (1023 * ∑ j ∈ range 8192, poly (dist0 j) + poly 0) / 8380417 ≤ 12933 / 10000 := by
  have a2 := (Nat.cast_le (α := ℝ)).2 moments.1
  have a4 := (Nat.cast_le (α := ℝ)).2 moments.2.1
  have a6 := (Nat.cast_le (α := ℝ)).2 moments.2.2
  rw [Nat.cast_ofNat] at a2 a4 a6
  have g0 : poly 0 = 1 := by simp [poly]
  rw [sum_poly, g0, div_le_iff₀ (by norm_num)]
  generalize (mom 2 : ℝ) = s2 at a2 ⊢
  generalize (mom 4 : ℝ) = s4 at a4 ⊢
  generalize (mom 6 : ℝ) = s6 at a6 ⊢
  linarith

/-- The exponential moment of one coefficient of `t₀`. -/
theorem mgf_low : (Ex fun r : Fq => Real.exp (7 / 10 * ((modpm r.val 8192 : ℝ) / 4096) ^ 2)) ≤ 12933 / 10000 := by
  have h1 : ∀ n : ℕ, Real.exp (7 / 10 * ((modpm n 8192 : ℝ) / 4096) ^ 2) ≤ poly (dist0 n) := fun n => by
    rw [div_pow, modpm_sq]
    exact exp_le_poly (by unfold dist0; split_ifs <;> omega)
  exact (Ex_mono (h := fun r : Fq => poly (dist0 r.val)) fun r => h1 r.val).trans ((Ex_dist0 poly).trans_le poly_num)

theorem Ex_prod {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T] (g : T → ℝ) :
    (Ex fun t : ι → T => ∏ i, g (t i)) = ∏ _i : ι, Ex g := by
  unfold Ex
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_pi, Nat.cast_prod]

/-- For a uniform `t`, the mean square of `t₀ / 4096` passes 0.407 with probability at most `2^-56`. -/
theorem Pr_lowLen : (Pr fun t => 1536 * (407 / 1000) ≤ lowLen t) ≤ 1 / 2 ^ 56 := by
  have h := Pr_markov (g := fun t : Vec 6 Fq => ∏ i, Real.exp (7 / 10 * ((modpm (t i).val 8192 : ℝ) / 4096) ^ 2))
    (fun t => prod_nonneg fun _ _ => (Real.exp_pos _).le) (pow_pos (Real.exp_pos (7 / 10 * (407 / 1000))) 1536)
  rw [Ex_prod fun r : Fq => Real.exp (7 / 10 * ((modpm r.val 8192 : ℝ) / 4096) ^ 2), ← pow_eq_prod, ← div_pow] at h
  refine (Pr_mono fun t ht => ?_).trans (h.trans ?_)
  · rw [← Real.exp_sum, ← Real.exp_nat_mul, ← mul_sum]
    refine Real.exp_le_exp.2 ?_
    have : lowLen t = ∑ i, ((modpm (t i).val 8192 : ℝ) / 4096) ^ 2 := by simp only [lowLen, low_form]
    rw [← this]; push_cast; linarith
  · have e := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 * (407 / 1000) by norm_num) 5
    have p0 : 0 ≤ Ex fun r : Fq => Real.exp (7 / 10 * ((modpm r.val 8192 : ℝ) / 4096) ^ 2) :=
      Ex_nonneg fun _ => (Real.exp_pos _).le
    have r : (Ex fun r : Fq => Real.exp (7 / 10 * ((modpm r.val 8192 : ℝ) / 4096) ^ 2)) /
        Real.exp (7 / 10 * (407 / 1000)) ≤ 39 / 40 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      refine mgf_low.trans (le_trans ?_ (mul_le_mul_of_nonneg_left e (by norm_num)))
      norm_num [sum_range_succ, Nat.factorial]
    exact (pow_le_pow_left₀ (div_nonneg p0 (Real.exp_pos _).le) r 1536).trans (by norm_num)

/-- `c v`, written as a sum over the coefficients of `c`. -/
theorem scale_eq (v : Vec 6 ℤ) (i : Fin (6 * 256)) : ∃ σ : Fin 256 → ℝ, (∀ a, σ a ^ 2 = 1) ∧
    ∀ c : Fin 256 → ℤ, ((scale c v i : ℤ) : ℝ) = ∑ a, (c a : ℝ) * (σ a * v (finProdFinEquiv (i.divNat, i.modNat - a))) := by
  refine ⟨fun a => if i.modNat - a ≤ i.modNat then 1 else -1, fun a => by beta_reduce; split_ifs <;> norm_num,
    fun c => ?_⟩
  simp only [scale, ringMul]
  rw [← Equiv.sum_comp (Equiv.subLeft i.modNat)]
  push_cast
  refine sum_congr rfl fun a _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  split_ifs <;> simp

/-- Over the challenge set, the mean of `‖c v‖²` is `49 ‖v‖²`. -/
theorem sum_ball_sq (v : Vec 6 ℤ) : ∑ c ∈ Challenge.ball 49, ∑ i, ((scale c v i : ℤ) : ℝ) ^ 2 =
    #(Challenge.ball 49) * (49 * ∑ i, (v i : ℝ) ^ 2) := by
  have one : ∀ i, ∑ c ∈ Challenge.ball 49, ((scale c v i : ℤ) : ℝ) ^ 2 =
      ∑ a, (∑ c ∈ Challenge.ball 49, (c a : ℝ) * c a) * (v (finProdFinEquiv (i.divNat, i.modNat - a)) : ℝ) ^ 2 := fun i => by
    obtain ⟨σ, hσ, h⟩ := scale_eq v i
    simp only [h, sq (∑ _, _), sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_eq_single a]
    · rw [sum_mul]; exact sum_congr rfl fun c _ => by
        linear_combination (c a : ℝ) * c a * (v (finProdFinEquiv (i.divNat, i.modNat - a)) : ℝ) ^ 2 * hσ a
    · intro b _ hb
      have := Challenge.sum_ball_cross 49 hb.symm
      rw [show (fun c : Fin 256 → ℤ => _) = fun c => (c a : ℝ) * c b * (σ a * v (finProdFinEquiv (i.divNat, i.modNat - a)) *
        (σ b * v (finProdFinEquiv (i.divNat, i.modNat - b)))) from funext fun c => by ring, ← sum_mul, this, zero_mul]
    · simp
  have turn : ∀ a : Fin 256, ∑ i : Fin (6 * 256), (v (finProdFinEquiv (i.divNat, i.modNat - a)) : ℝ) ^ 2 =
      ∑ i, (v i : ℝ) ^ 2 := fun a => by
    rw [← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv fun i => (v i : ℝ) ^ 2,
      ← Equiv.sum_comp ((Equiv.refl (Fin 6)).prodCongr (Equiv.subRight a)) fun p => (v (finProdFinEquiv p) : ℝ) ^ 2]
    exact sum_congr rfl fun p _ => by rw [Ring.divNat_pair, Ring.modNat_pair]; rfl
  rw [sum_comm, sum_congr rfl fun i _ => one i, sum_comm]
  simp only [← mul_sum, turn]
  rw [← sum_mul, sum_comm, sum_congr rfl fun c hc => Challenge.sum_sq_coeff hc, sum_const, nsmul_eq_mul]
  push_cast; ring

theorem load_nonneg (t : Vec 6 Fq) (o : Out) : 0 ≤ load t o := sum_nonneg fun _ _ => sq_nonneg _
theorem load_le (t : Vec 6 Fq) (o : Out) : load t o ≤ 256 := by
  refine (sum_le_card_nsmul _ _ ((200704 / 523383) ^ 2) fun i _ => ?_).trans (by
    rw [card_univ, Fintype.card_fin]; norm_num)
  rw [← sq_abs, abs_div, abs_of_pos (show (0 : ℝ) < 523383 by norm_num)]
  refine pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by norm_num)) (div_le_div_of_nonneg_right ?_ (by norm_num)) 2
  exact_mod_cast abs_scale_low o t i

theorem short_stream : (Challenge.dp (List.range' 207 49) 248).headD 0 * 2 ^ 256 ≤ 256 ^ 248 := by decide +kernel

/-- The mean over a uniform stream. A stream of 256 bytes falls short with probability at most `2^-256`. -/
theorem Ex_load (t : Vec 6 Fq) : Ex (load t) ≤ 49 * (4096 / 523383) ^ 2 * lowLen t + 1 / 2 ^ 248 := by
  let F : (Fin 256 → ℤ) → ℝ := fun c => ∑ i, (((scale c (low t) i : ℤ) : ℝ) / 523383) ^ 2
  have F0 : ∀ c, 0 ≤ F c := fun c => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ o : Out, load t o ≤ (∑ c ∈ Challenge.ball 49, (if Challenge.sampleInBall (List.ofFn o) = some c then 1 else 0) * F c) +
      (if Challenge.sampleInBall (List.ofFn o) = none then 1 else 0) * 256 := fun o => by
    cases e : Challenge.sampleInBall (List.ofFn o) with
    | none => simpa using load_le t o
    | some c =>
      simp only [Option.some.injEq, ite_mul, one_mul, zero_mul, sum_ite_eq, if_pos (Challenge.sampleInBall_mem e),
        reduceCtorEq, if_false, add_zero]
      exact le_of_eq (by simp only [load, ct0, F, Challenge.tie e])
  have cnt : ∀ P : List (Fin 256) → Prop, (Pr fun o : Out => P (List.ofFn o)) =
      Challenge.streamCount (8 + 248) P / 256 ^ 256 := fun P => by
    unfold Pr Challenge.streamCount
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (Pr fun o : Out => Challenge.sampleInBall (List.ofFn o) = none) ≤ 1 / 2 ^ 256 := by
    rw [cnt fun s => Challenge.sampleInBall s = none, Challenge.count_fail, Challenge.failCount_eq_dp,
      div_le_div_iff₀ (by positivity) (by positivity), show (256 : ℝ) ^ 256 = 256 ^ 8 * 256 ^ 248 by rw [← pow_add]]
    have := (Nat.cast_le (α := ℝ)).2 short_stream
    push_cast at this ⊢
    nlinarith
  have h3 : ∀ c ∈ Challenge.ball 49, (Pr fun o : Out => Challenge.sampleInBall (List.ofFn o) = some c) =
      Challenge.hits 248 / 256 ^ 256 := fun c hc => by
    rw [cnt fun s => Challenge.sampleInBall s = some c, Challenge.count_some _ hc]
  have h4 : (Challenge.hits 248 : ℝ) / 256 ^ 256 * #(Challenge.ball 49) ≤ 1 := by
    have := Pr_le_one fun o : Out => Challenge.sampleInBall (List.ofFn o) ≠ none
    rw [cnt fun s => Challenge.sampleInBall s ≠ none, Challenge.count_success] at this
    push_cast at this
    rwa [div_mul_eq_mul_div]
  have h5 : ∑ c ∈ Challenge.ball 49, F c = #(Challenge.ball 49) * (49 * (4096 / 523383) ^ 2 * lowLen t) := by
    simp only [F, lowLen, div_pow, ← sum_div]
    rw [sum_ball_sq]; ring
  have l0 : 0 ≤ 49 * (4096 / 523383) ^ 2 * lowLen t :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  refine (Ex_mono h1).trans ?_
  rw [Ex_add, Ex_sum, Ex_mul_const]
  have e2 : (Ex fun o : Out => if Challenge.sampleInBall (List.ofFn o) = none then (1 : ℝ) else 0) =
      Pr fun o : Out => Challenge.sampleInBall (List.ofFn o) = none := by rw [Pr_eq_Ex]; congr!
  have e3 : ∀ c ∈ Challenge.ball 49, (Ex fun o : Out => (if Challenge.sampleInBall (List.ofFn o) = some c then (1 : ℝ) else 0) * F c) =
      Challenge.hits 248 / 256 ^ 256 * F c := fun c hc => by
    rw [Ex_mul_const, ← h3 c hc, Pr_eq_Ex]; congr!
  rw [sum_congr rfl e3, ← mul_sum, h5, e2, ← mul_assoc]
  have := mul_le_mul_of_nonneg_right h4 l0
  have e4 : (1 : ℝ) / 2 ^ 256 * 256 = 1 / 2 ^ 248 := by norm_num
  linarith
end LowerBounds.Aggregate.MLDSA
