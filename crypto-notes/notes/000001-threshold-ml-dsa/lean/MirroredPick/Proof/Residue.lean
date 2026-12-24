import MirroredPick.Statement.Residue
import Common.Tools.Hybrid
import Common.Tools.Calls
/-! # The missing residue: one opening, and a run of openings -/
noncomputable section
namespace MirroredPick
open Classical Finset Common
open scoped ENNReal

theorem P_real : (P : ℝ) = 524243 * 2 ^ 53 + 1 := by
  rw [show P = 524243 * 2 ^ 53 + 1 from rfl]; norm_num

theorem exp_le_second {x : ℝ} (h : |x| ≤ 1 / 100) : Real.exp x ≤ 1 + x + 0.51 * x ^ 2 := by
  have e := (abs_le.1 (Real.exp_bound (x := x) (h.trans (by norm_num)) (n := 3) (by norm_num))).2
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at e
  have s : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ', sq_abs]
  rw [s] at e
  have := mul_le_mul_of_nonneg_right h (sq_nonneg x)
  norm_num at e ⊢
  nlinarith

theorem real_moment {ι : Type} [Fintype ι] {N A : ℝ} {b : ℕ} (hN : (Fintype.card ι : ℝ) = N) (N2 : 2 ≤ N) (hA : 2 ^ 34 ≤ A)
    (hb : (b : ℝ) ≤ 2 ^ 16) (hN' : 2 ^ 34 ≤ N) {π : ι → ℝ} (π0 : ∀ v, 0 ≤ π v) (πA : ∀ v, π v ≤ A⁻¹) (sum : ∑ v, π v = 1) :
    ∑ v, N⁻¹ * (N * ((1 - π v) / (N - 1))) ^ b ≤ 1 + 0.51 * b ^ 2 / (A * (N - 1)) := by
  have A0 : 0 < A := by linarith [show (0 : ℝ) < 2 ^ 34 by norm_num]
  have N0 : 0 < N := by linarith
  have N1 : 0 < N - 1 := by linarith
  have Ai : A⁻¹ ≤ 1 / 2 ^ 34 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hA
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  let z v := (1 - N * π v) / (N - 1)
  have term (v : ι) : (N * ((1 - π v) / (N - 1))) ^ b ≤ 1 + b * z v + 0.51 * (b * z v) ^ 2 := by
    have e : N * ((1 - π v) / (N - 1)) = z v + 1 := by simp only [z]; field_simp; ring
    have zl : -(1 / 2 ^ 33) ≤ z v := by
      rw [le_div_iff₀ N1]; have := (πA v).trans Ai; nlinarith
    have zu : z v ≤ 1 / 2 ^ 33 := by
      rw [div_le_iff₀ N1]; have := mul_nonneg N0.le (π0 v); nlinarith
    rw [e]
    refine (pow_le_pow_left₀ (by linarith [show (1 : ℝ) / 2 ^ 33 ≤ 1 by norm_num]) (Real.add_one_le_exp _) b).trans ?_
    rw [← Real.exp_nat_mul]
    refine exp_le_second ?_
    rw [abs_mul, abs_of_nonneg b0]
    exact (mul_le_mul hb (abs_le.2 ⟨zl, zu⟩) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have z1 : ∑ v, z v = 0 := by
    simp only [z]
    rw [← sum_div, sum_sub_distrib, ← mul_sum, sum]; simp [hN]
  have sq : ∑ v, π v ^ 2 ≤ A⁻¹ := by
    refine (sum_le_sum fun v _ => (?_ : π v ^ 2 ≤ A⁻¹ * π v)).trans (by rw [← mul_sum, sum, mul_one])
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (πA v) (π0 v)
  have z2 : ∑ v, z v ^ 2 ≤ N / (A * (N - 1)) := by
    have e : ∑ v, z v ^ 2 = (N ^ 2 * ∑ v, π v ^ 2 - N) / (N - 1) ^ 2 := by
      have (v : ι) : z v ^ 2 = (1 - 2 * N * π v + N ^ 2 * π v ^ 2) / (N - 1) ^ 2 := by simp only [z]; rw [div_pow]; ring
      simp only [this]
      rw [← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum]
      simp only [sum_const, card_univ, nsmul_eq_mul, hN]; ring
    rw [e, div_le_iff₀ (by positivity)]
    have r : N / (A * (N - 1)) * (N - 1) ^ 2 = N * (N - 1) * A⁻¹ := by field_simp
    have a1 : A⁻¹ ≤ 1 := Ai.trans (by norm_num)
    rw [r]
    have := mul_le_mul_of_nonneg_left sq (sq_nonneg N)
    nlinarith
  rw [← mul_sum, inv_mul_le_iff₀ N0]
  refine (sum_le_sum fun v _ => term v).trans ?_
  simp only [sum_add_distrib, mul_pow, ← mul_sum, z1, sum_const, card_univ, nsmul_eq_mul, hN]
  have := mul_le_mul_of_nonneg_left z2 (show 0 ≤ 0.51 * (b : ℝ) ^ 2 by positivity)
  have e : 0.51 * (b : ℝ) ^ 2 * (N / (A * (N - 1))) = N * (0.51 * b ^ 2 / (A * (N - 1))) := by ring
  nlinarith

/-- The mask as a residue. -/
def maskLaw : PMF (ZMod P) := (interval 0 (P - 2)).map (↑)

theorem maskLaw_apply (z : ZMod P) : maskLaw z = if z ≠ -1 then ((P - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  have two : P - 2 + 1 = P - 1 := rfl
  have last : ((P - 1 : ℕ) : ZMod P) = -1 := by
    rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne P)), ZMod.natCast_self]; simp
  have lt (i : Fin (P - 2 + 1)) : i.val < P := i.2.trans_le (Nat.sub_le P 1)
  rw [← mean_ind_eq, maskLaw, interval, mean_map, mean_map', mean_unif, Fintype.card_fin]
  simp only [zero_add, Int.cast_natCast]
  split_ifs with h
  · have hz : z.val < P - 2 + 1 := by
      have h1 := z.val_lt
      have h2 : z.val ≠ P - 1 := fun e => h (by rw [← ZMod.natCast_zmod_val z, e, last])
      omega
    rw [sum_eq_single (⟨z.val, hz⟩ : Fin (P - 2 + 1)), ind_pos (ZMod.natCast_zmod_val z), one_div, two]
    · exact fun i _ hi => ind_neg fun e => hi (Fin.ext ((ZMod.val_cast_of_lt (lt i)).symm.trans (congrArg ZMod.val e)))
    · exact fun h => absurd (mem_univ _) h
  · rw [sum_eq_zero fun i _ => ind_neg fun e => ?_, ENNReal.zero_div]
    have e2 := congrArg ZMod.val (e.trans ((not_not.1 h).trans last.symm))
    rw [ZMod.val_cast_of_lt (lt i), ZMod.val_cast_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne P)) one_pos)] at e2
    have := i.2
    omega

variable {B : Type} (val : B → ZMod P) (D : ZMod P) (μ : PMF B)

/-- The chance that `a` leaves the mask a preimage. -/
def passes (v : ZMod P) : ℝ≥0∞ := μ.toOuterMeasure {a | v - D - val a ≠ -1}

theorem mean_old (g : ZMod P × B → ℝ≥0∞) : mean (old val D μ) g =
    ∑ v, ((P - 1 : ℕ) : ℝ≥0∞)⁻¹ * passes val D μ v * mean (further val D μ v) fun a => g (v, a) := by
  have a : mean (old val D μ) g = mean μ fun a => mean maskLaw fun ρ => g (D + ρ + val a, a) := by
    rw [← mean_comm, maskLaw, mean_map]; simp [old]
  have b (a : B) : mean maskLaw (fun ρ => g (D + ρ + val a, a)) =
      ∑ v, ((P - 1 : ℕ) : ℝ≥0∞)⁻¹ * if v - D - val a ≠ -1 then g (v, a) else 0 := by
    rw [mean, tsum_fintype]
    refine Fintype.sum_equiv (Equiv.addRight (D + val a)) _ _ fun ρ => ?_
    rw [Equiv.coe_addRight, show ρ + (D + val a) - D - val a = ρ by ring, maskLaw_apply,
      show D + ρ + val a = ρ + (D + val a) by ring]
    split_ifs <;> simp
  rw [a]
  simp only [b]
  rw [mean_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mean_mul, mul_assoc, passes, further, mul_mean_given]
  congr! 4

theorem old_fst (v : ZMod P) : (old val D μ).map Prod.fst v = ((P - 1 : ℕ) : ℝ≥0∞)⁻¹ * passes val D μ v := by
  rw [← mean_ind_eq, mean_map, mean_old]
  simp only [mean_const]
  rw [sum_eq_single v (fun w _ h => by rw [ind_neg h, mul_zero]) (by simp), ind_pos rfl, mul_one]

theorem old_eq : old val D μ = ((old val D μ).map Prod.fst).bind fun v => (further val D μ v).map (v, ·) :=
  ext_mean fun g => by
    rw [mean_bind, mean_old, mean, tsum_fintype]
    simp only [old_fst, mean_map]

theorem new_eq : new val D μ = (unif (ZMod P)).bind fun v => (further val D μ v).map (v, ·) :=
  ext_mean fun g => by simp [new]

theorem passes_toReal (v : ZMod P) : (passes val D μ v).toReal = 1 - (μ.map val (v - D + 1)).toReal := by
  have := toReal_event_compl μ {a | val a = v - D + 1}
  rw [← mean_ind_eq, mean_map, mean_ind, ← this, passes]
  congr 2
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
  exact not_congr ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩

theorem moment : Moment := by
  intro A hA B val x
  have A0 : (2 : ℝ) ^ 34 ≤ A := by exact_mod_cast hA
  have N0 : (0 : ℝ) < P := by rw [P_real]; norm_num
  have N1 : (0 : ℝ) < P - 1 := by rw [P_real]; norm_num
  have c1 : ((P - 1 : ℕ) : ℝ) = P - 1 := by rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne P)), Nat.cast_one]
  let π (v : ZMod P) : ℝ := (x.law.map val (v - x.value + 1)).toReal
  have πA (v : ZMod P) : π v ≤ (A : ℝ)⁻¹ := by
    have := ENNReal.toReal_mono (by simpa using show A ≠ 0 by omega) (x.spread (v - x.value + 1))
    rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast] at this
  have π1 (v : ZMod P) : π v ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  have sum : ∑ v, π v = 1 := by
    have := (x.law.map val).tsum_coe
    rw [tsum_fintype, ← Equiv.sum_comp (Equiv.addRight (-x.value + 1))] at this
    rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ← ENNReal.toReal_one, ← this]
    exact congrArg _ (sum_congr rfl fun v _ => congrArg _ (by simp only [Equiv.coe_addRight]; ring))
  have key := real_moment (ι := ZMod P) (N := P) (A := A) (b := 65536) (by simp) (by rw [P_real]; norm_num) A0 (by norm_num)
    (by rw [P_real]; norm_num) (π := π) (fun _ => ENNReal.toReal_nonneg) πA sum
  have β : (2 : ℝ) ^ 16 = (65536 : ℕ) := by norm_num
  rw [old_eq, new_eq, β]
  generalize (65536 : ℕ) = b at key β ⊢
  refine (renyi_bind_left (by rw [← β]; norm_num) _ _ _).trans (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal key))
  have nn' (v : ZMod P) : 0 ≤ (1 - π v) / (P - 1) := div_nonneg (by linarith [π1 v]) N1.le
  rw [renyi_eq_sum, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun v _ =>
    mul_nonneg (inv_nonneg.2 N0.le) (pow_nonneg (mul_nonneg N0.le (nn' v)) _)]
  refine sum_congr rfl fun v _ => ?_
  have nn := nn' v
  have e1 : (old val x.value x.law).map Prod.fst v = .ofReal ((1 - π v) / (P - 1)) := by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), old_fst, ENNReal.toReal_mul, passes_toReal, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, c1, inv_mul_eq_div]
  have e2 : unif (ZMod P) v = .ofReal (P : ℝ)⁻¹ := by
    rw [unif_apply, ZMod.card, ENNReal.ofReal_inv_of_pos N0, ENNReal.ofReal_natCast]
  rw [e1, e2, ENNReal.ofReal_rpow_of_nonneg nn (Nat.cast_nonneg b), ENNReal.ofReal_rpow_of_pos (inv_pos.2 N0),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg nn _)]
  refine congrArg _ ?_
  rw [Real.rpow_natCast, Real.rpow_sub (inv_pos.2 N0), Real.rpow_one, Real.rpow_natCast, mul_pow, inv_pow, div_inv_eq_mul]
  ring

theorem power_le {r : ℝ} {N : ℕ} (r0 : 0 ≤ r) (h : N * r ≤ 1) : ENNReal.ofReal (1 + r) ^ N ≤ .ofReal (Real.exp 1) := by
  rw [← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) (add_comm r 1 ▸ Real.add_one_le_exp r) N).trans ?_)
  rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 h

theorem residue : Residue := by
  intro A hA B α val game calls E
  have ha : (1 : ℝ) < 2 ^ 16 := by norm_num
  have A0 : (2 : ℝ) ^ 34 ≤ A := by exact_mod_cast hA
  have N1 : (P : ℝ) - 1 = 524243 * 2 ^ 53 := by rw [P_real]; ring
  have r0 : 0 ≤ (0.51 : ℝ) * (2 ^ 16) ^ 2 / (A * (P - 1)) := by rw [N1]; positivity
  have small : ((2 ^ 74 : ℕ) : ℝ) * ((0.51 : ℝ) * (2 ^ 16) ^ 2 / (A * (P - 1))) ≤ 1 := by
    rw [N1, ← mul_div_assoc, div_le_one (by positivity)]; push_cast; nlinarith
  have run := renyi_lawWith (Inv := fun _ : Unit => True) (o := fun _ => true)
    (h := fun (x : Opening val A) _ => (old val x.value x.law).map (·, ()))
    (h' := fun (x : Opening val A) _ => (new val x.value x.law).map (·, ())) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ h => absurd rfl h) ha (ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right r0))
    (fun x _ _ _ => (renyi_map ha ..).trans (moment A hA B val x)) game _ () calls.law trivial
  have all : renyi (2 ^ 16) (play val (old val) game) (play val (new val) game) ≤ .ofReal (Real.exp 1) :=
    (renyi_map ha ..).trans (run.trans (power_le r0 small))
  refine (event_le_renyi ha (ne_top_of_le_ne_top ENNReal.ofReal_ne_top all) E).trans ?_
  rw [one_div]
  gcongr
  refine (ENNReal.rpow_le_rpow all (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, one_mul]

end MirroredPick
