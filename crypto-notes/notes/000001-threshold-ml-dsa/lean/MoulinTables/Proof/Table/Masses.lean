import MoulinTables.Proof.Moment.Defs
import MoulinCores.Proof.Table.Magnitudes

/-! # The masses of the four tables -/
noncomputable section
namespace MoulinTables.Moment
open Common Common.Gauss Finset Real
open MoulinCores (byMass restAtZero mean_byMass)
open scoped ENNReal
set_option exponentiation.threshold 400

def termLo (b m : ℕ) : ℕ := b ^ (m * m) * 2 ^ 200 / 2 ^ (160 * (m * m))
def termHi (b m : ℕ) : ℕ := b ^ (m * m) * 2 ^ 200 / 2 ^ (160 * (m * m)) + 1
def sumLo (b : ℕ) : ℕ := termLo b 0 + 2 * ∑ m ∈ range 39, termLo b (m + 1)
def sumHi (b : ℕ) : ℕ := termHi b 0 + 2 * ∑ m ∈ range 39, termHi b (m + 1) + 4 * termHi b 40
/-- A candidate for the floor of the mass. -/
def guess (lo hi k m : ℕ) : ℕ := 2 ^ (k + 1) * termLo lo m / sumHi hi
/-- The base of the Gaussian weights lies between two numbers in the unit `2^-160`. -/
def Base (v : ℝ) (lo hi : ℕ) : Prop := 0 < v ∧ v ≤ 8 ∧ (lo : ℝ) / 2 ^ 160 ≤ exp (-(1 / (2 * v))) ∧ exp (-(1 / (2 * v))) ≤ (hi : ℝ) / 2 ^ 160

section
variable {v : ℝ} {lo hi : ℕ}
theorem rho_nat (hv : 0 < v) (m : ℕ) : rho √v m = exp (-(1 / (2 * v))) ^ (m * m) := by
  rw [← Real.exp_nat_mul]; unfold rho; rw [sq_sqrt hv.le]; congr 1; push_cast; field_simp
theorem term_mem (h : Base v lo hi) (m : ℕ) : (termLo lo m : ℝ) ≤ 2 ^ 200 * rho √v m ∧ 2 ^ 200 * rho √v m ≤ termHi hi m := by
  rw [rho_nat h.1]
  have e (b : ℕ) : ((b ^ (m * m) * 2 ^ 200 : ℕ) : ℝ) / (2 ^ (160 * (m * m)) : ℕ) = 2 ^ 200 * ((b : ℝ) / 2 ^ 160) ^ (m * m) := by
    push_cast; rw [div_pow, ← pow_mul]; ring
  constructor
  · refine Nat.cast_div_le.trans ?_
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.2.2.1 _) (by positivity)
  · have := Nat.lt_floor_add_one (((hi ^ (m * m) * 2 ^ 200 : ℕ) : ℝ) / (2 ^ (160 * (m * m)) : ℕ))
    rw [Nat.floor_div_eq_div, e] at this
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h.2.2.2 _) (by positivity)) ?_
    simpa only [termHi, Nat.cast_add, Nat.cast_one] using this.le
theorem theta_split {s : ℝ} (h : 0 < s) : theta s 0 = rho s 0 + 2 * ∑ m ∈ range 39, rho s (m + 1 : ℕ) + 2 * ∑' n : ℕ, rho s (n + 40 : ℕ) := by
  have hs : Summable fun j : ℤ => rho s j := by simpa using summable_rho h 0
  have h1 : Summable fun n : ℕ => rho s n := by simpa [Function.comp_def] using hs.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => rho s (n + 1 : ℕ) := (summable_nat_add_iff 1).2 h1
  have e (n : ℕ) : rho s ((-(n + 1) : ℤ) : ℝ) = rho s (n + 1 : ℕ) := by rw [← rho_neg]; push_cast; ring_nf
  have e0 : theta s 0 = ∑' j : ℤ, rho s j := by unfold theta; simp
  rw [e0, tsum_of_nat_of_neg_add_one (f := fun j : ℤ => rho s j) (by simpa using h1) (by simpa only [e] using h2)]
  simp only [e, Int.cast_natCast]
  rw [h1.tsum_eq_zero_add, ← h2.sum_add_tsum_nat_add 39]
  simp only [Nat.cast_zero, add_assoc]; ring
theorem tail_le (h : Base v lo hi) : ∑' n : ℕ, rho √v (n + 40 : ℕ) ≤ 2 * rho √v (40 : ℕ) := by
  set a := exp (-(1 / (2 * v))) with ha
  have hv := h.1
  have a0 : 0 < a := exp_pos _
  have a1 : a ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hh : a ^ 80 ≤ 1 / 2 := by
    rw [ha, ← Real.exp_nat_mul]
    have : (5 : ℝ) ≤ 80 * (1 / (2 * v)) := by rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith [h.2.1]
    have e := Real.add_one_le_exp (80 * (1 / (2 * v)))
    rw [show ((80 : ℕ) : ℝ) * -(1 / (2 * v)) = -(80 * (1 / (2 * v))) by push_cast; ring, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  have le (n : ℕ) : rho √v (n + 40 : ℕ) ≤ rho √v (40 : ℕ) * (1 / 2) ^ n := by
    rw [rho_nat hv, rho_nat hv, ← ha]
    calc a ^ ((n + 40) * (n + 40)) ≤ a ^ (40 * 40 + 80 * n) := pow_le_pow_of_le_one a0.le a1 (by nlinarith)
      _ = a ^ (40 * 40) * (a ^ 80) ^ n := by rw [pow_add, pow_mul a 80]
      _ ≤ _ := by gcongr
  have hg := (hasSum_geometric_two).mul_left (rho √v (40 : ℕ))
  have := Summable.tsum_le_tsum le (.of_nonneg_of_le (fun _ => (rho_pos _ _).le) le hg.summable) hg.summable
  rw [hg.tsum_eq] at this; linarith
theorem theta_between (h : Base v lo hi) : (sumLo lo : ℝ) ≤ 2 ^ 200 * theta √v 0 ∧ 2 ^ 200 * theta √v 0 ≤ sumHi hi := by
  have s1 : ∑ m ∈ range 39, (termLo lo (m + 1) : ℝ) ≤ 2 ^ 200 * ∑ m ∈ range 39, rho √v (m + 1 : ℕ) := by
    rw [mul_sum]; exact sum_le_sum fun m _ => (term_mem h _).1
  have s2 : 2 ^ 200 * ∑ m ∈ range 39, rho √v (m + 1 : ℕ) ≤ ∑ m ∈ range 39, (termHi hi (m + 1) : ℝ) := by
    rw [mul_sum]; exact sum_le_sum fun m _ => (term_mem h _).2
  have t0 := term_mem h 0
  have t40 := (term_mem h 40).2
  have f0 : 0 ≤ ∑' n : ℕ, rho √v (n + 40 : ℕ) := tsum_nonneg fun _ => (rho_pos _ _).le
  have f1 := tail_le h
  rw [Nat.cast_zero] at t0
  rw [theta_split (sqrt_pos.2 h.1), sumLo, sumHi]
  push_cast at s1 s2 t40 f0 f1 ⊢
  constructor <;> nlinarith [t0.1, t0.2]
theorem floor_mass (h : Base v lo hi) {k m : ℕ} (c : 2 ^ (k + 1) * termHi hi m < (guess lo hi k m + 1) * sumLo lo) :
    ⌊2 ^ k * (2 * (gauss √v 0 (m : ℤ)).toReal)⌋₊ = guess lo hi k m := by
  have s := sqrt_pos.2 h.1
  have θ := theta_pos s 0
  obtain ⟨z1, z2⟩ := theta_between h
  obtain ⟨t1, t2⟩ := term_mem h m
  have c : (2 : ℝ) ^ (k + 1) * termHi hi m < (guess lo hi k m + 1) * sumLo lo := by exact_mod_cast c
  have d : (guess lo hi k m : ℝ) * sumHi hi ≤ 2 ^ (k + 1) * termLo lo m := by exact_mod_cast Nat.div_mul_le_self _ _
  have e : 2 ^ k * (2 * (gauss √v 0 (m : ℤ)).toReal) = 2 ^ (k + 1) * (2 ^ 200 * rho √v m) / (2 ^ 200 * theta √v 0) := by
    rw [gauss_apply_real s.ne']; simp only [Int.cast_natCast, sub_zero]; field_simp; ring
  have g0 : (0 : ℝ) ≤ guess lo hi k m := Nat.cast_nonneg _
  have T : 0 < 2 ^ 200 * theta √v 0 := by positivity
  generalize guess lo hi k m = a at c d g0 ⊢
  generalize (sumLo lo : ℝ) = sl at z1 c
  generalize (sumHi hi : ℝ) = sh at z2 d
  generalize (termLo lo m : ℝ) = tl at t1 d
  generalize (termHi hi m : ℝ) = th at t2 c
  have k0 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
  rw [Nat.floor_eq_iff (by positivity), e, le_div_iff₀ T, div_lt_iff₀ T]
  exact ⟨(mul_le_mul_of_nonneg_left z2 g0).trans (d.trans (mul_le_mul_of_nonneg_left t1 k0)),
    (mul_le_mul_of_nonneg_left t2 k0).trans_lt (c.trans_le (mul_le_mul_of_nonneg_left z1 (add_nonneg g0 zero_le_one)))⟩
end

theorem base_of {a : ℝ} {lo hi : ℕ} (h0 : 0 < a) (h1 : a ≤ 1) (l : (lo : ℝ) / 2 ^ 160 * (∑ m ∈ range 30, a ^ m / m.factorial +
    a ^ 30 * (30 + 1) / (Nat.factorial 30 * 30)) ≤ 1) (u : 1 ≤ (hi : ℝ) / 2 ^ 160 * ∑ m ∈ range 30, a ^ m / m.factorial) :
    (lo : ℝ) / 2 ^ 160 ≤ exp (-a) ∧ exp (-a) ≤ (hi : ℝ) / 2 ^ 160 := by
  have p1 := Real.sum_le_exp_of_nonneg h0.le 30
  have p2 := Real.exp_bound' h0.le h1 (n := 30) (by norm_num)
  have hp := exp_pos a
  rw [exp_neg, ← one_div, le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨le_trans (by gcongr; exact_mod_cast p2) l, u.trans (by gcongr)⟩
theorem base_wideA : Base (8 / 3) 1211627413615649717112987908044862522049568568039 1211627413615649717112987908044862522049568568042 := ⟨by norm_num, by norm_num, by
  rw [show (1 : ℝ) / (2 * (8 / 3)) = 3 / 16 by norm_num]; refine base_of (by norm_num) (by norm_num) ?_ ?_ <;> norm_num [sum_range_succ, Nat.factorial]⟩
theorem base_narrowA : Base 8 1372953729431933210957459868052128885098077389158 1372953729431933210957459868052128885098077389161 := ⟨by norm_num, by norm_num, by
  rw [show (1 : ℝ) / (2 * 8) = 1 / 16 by norm_num]; refine base_of (by norm_num) (by norm_num) ?_ ?_ <;> norm_num [sum_range_succ, Nat.factorial]⟩
theorem base_wideB : Base (6.8 / 3) 1172192809187820257088971873396112987776258544705 1172192809187820257088971873396112987776258544708 := ⟨by norm_num, by norm_num, by
  rw [show (1 : ℝ) / (2 * (6.8 / 3)) = 15 / 68 by norm_num]; refine base_of (by norm_num) (by norm_num) ?_ ?_ <;> norm_num [sum_range_succ, Nat.factorial]⟩
theorem base_narrowB : Base 6.8 1357894059729719525440601438584956832131908868482 1357894059729719525440601438584956832131908868485 := ⟨by norm_num, by norm_num, by
  rw [show (1 : ℝ) / (2 * 6.8) = 5 / 68 by norm_num]; refine base_of (by norm_num) (by norm_num) ?_ ?_ <;> norm_num [sum_range_succ, Nat.factorial]⟩

theorem leading_eq (x : ℕ) : Row.leading x = x - x % 2 ^ (x.log2 + 1 - 57) := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · simp [Row.leading]
  · have : x.size = x.log2 + 1 := le_antisymm (Nat.size_le.2 Nat.lt_log2_self) (Nat.lt_size.2 (Nat.log2_self_le h.ne'))
    rw [Row.leading, this]

/-- The checks on a list: each mass off 0 is the cut floor, and the masses fill the table. -/
def Checks (lo hi k n : ℕ) (cut : ℕ → ℕ) (ms : List ℕ) : Prop :=
  (∀ m < n + 1, m ≠ 0 → 2 ^ (k + 1) * termHi hi m < (guess lo hi k m + 1) * sumLo lo ∧ cut (guess lo hi k m) = ms.getD m 0) ∧
  ∑ m ∈ range (n + 1), ms.getD m 0 = 2 ^ k ∧ ms.length ≤ n + 1
instance (lo hi k n cut ms) : Decidable (Checks lo hi k n cut ms) := by unfold Checks; infer_instance

theorem rest_eq {v : ℝ} {lo hi k n : ℕ} {cut : ℕ → ℕ} {ms : List ℕ} (h : Base v lo hi) (c : Checks lo hi k n cut ms) (j : Fin (n + 1)) :
    restAtZero k (fun m : Fin (n + 1) => cut ⌊2 ^ k * (2 * (gauss √v 0 (m.val : ℤ)).toReal)⌋₊) j = ms.getD j 0 := by
  have e (i : Fin (n + 1)) (hi : i ≠ 0) : cut ⌊2 ^ k * (2 * (gauss √v 0 (i.val : ℤ)).toReal)⌋₊ = ms.getD i 0 := by
    obtain ⟨a, b⟩ := c.1 i i.2 fun e => hi (Fin.ext e)
    rw [floor_mass h a, b]
  unfold restAtZero
  split_ifs with h0
  · rw [sum_congr rfl fun i hi => e i (mem_filter.1 hi).2, h0, ← c.2.1, ← Fin.sum_univ_eq_sum_range (fun m => ms.getD m 0),
      ← add_sum_erase _ _ (mem_univ 0), filter_ne' univ (0 : Fin (n + 1))]
    simp
  · exact e j h0

/-- A mean over a signed table. -/
theorem mean_signed {n k : ℕ} {w : Fin (n + 1) → ℕ} {ms : List ℕ} (hw : ∀ j, w j = ms.getD j 0) (hs : ∑ m ∈ range (n + 1), ms.getD m 0 = 2 ^ k)
    (f : ℤ → ℝ≥0∞) : mean (Row.signed w) f = ∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ≥0∞) / 2 ^ (k + 1) * (f m + f (-m)) := by
  have t : ∑ j, w j = 2 ^ k := by simp only [hw]; rw [Fin.sum_univ_eq_sum_range (fun m => ms.getD m 0), hs]
  have e : mean (Row.signed w) f = mean (byMass w) fun m => (f m.val + f (-m.val)) / 2 := by
    show mean (PMF.bind _ _) f = _
    rw [mean_bind]
    refine congrArg _ (funext fun m => ?_)
    show mean (PMF.bind _ _) f = _
    rw [mean_bind, mean_unif]
    have (x : ℤ) : mean (pure x : PMF ℤ) f = f x := mean_pure x f
    simp [this, add_comm]
  rw [e, mean_byMass _ (by rw [t]; positivity), t]
  simp only [hw]
  rw [Fin.sum_univ_eq_sum_range (fun m => (ms.getD m 0 : ℝ≥0∞) / (2 ^ k : ℕ) * ((f m + f (-m)) / 2)) (n + 1)]
  refine sum_congr rfl fun m _ => ?_
  have : ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ * 2⁻¹ = (2 ^ (k + 1))⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp), pow_succ]; norm_num
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← this]; ring

theorem signed_apply {n k : ℕ} {w : Fin (n + 1) → ℕ} {ms : List ℕ} (hw : ∀ j, w j = ms.getD j 0) (hs : ∑ m ∈ range (n + 1), ms.getD m 0 = 2 ^ k)
    (hl : ms.length ≤ n + 1) (x : ℤ) : Row.signed w x = .ofReal (massOf ms k x) := by
  rw [← mean_ind_eq, mean_signed hw hs]
  by_cases hx : x.natAbs < n + 1
  · rw [sum_eq_single x.natAbs (fun m _ h => by rw [ind_neg (by omega), ind_neg (by omega)]; simp) (by simp [hx])]
    have two : (2 : ℝ≥0∞) ^ (k + 1) = .ofReal (2 ^ (k + 1)) := by rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [two, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity), massOf]
    split_ifs with h
    · rw [ind_pos (by omega), ind_pos (by omega), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [pow_succ]; field_simp; norm_num
    · rcases Int.natAbs_eq x with e | e
      · rw [ind_pos e.symm, ind_neg (by omega)]; simp
      · rw [ind_neg (by omega), ind_pos e.symm]; simp
  · rw [massOf, List.getD_eq_default _ _ (by omega), sum_eq_zero fun m hm => by
      have := mem_range.1 hm
      rw [ind_neg (by omega), ind_neg (by omega)]; simp]
    simp

theorem checks_wideA : Checks 1211627413615649717112987908044862522049568568039 1211627413615649717112987908044862522049568568042 51 15 id wideA := by decide +kernel
theorem checks_wideB : Checks 1172192809187820257088971873396112987776258544705 1172192809187820257088971873396112987776258544708 50 15 id wideB := by decide +kernel
theorem checks_narrowA : Checks 1372953729431933210957459868052128885098077389158 1372953729431933210957459868052128885098077389161 63 31 (fun x => x - x % 2 ^ (x.log2 + 1 - 57)) narrowA := by decide +kernel
theorem checks_narrowB : Checks 1357894059729719525440601438584956832131908868482 1357894059729719525440601438584956832131908868485 63 31 id narrowB := by decide +kernel

theorem wide_eq (r : Row) (j : Fin 16) : r.wideMasses j = (wideList r).getD j 0 := by
  cases r
  exacts [rest_eq base_wideA checks_wideA j, rest_eq base_wideA checks_wideA j, rest_eq base_wideA checks_wideA j, rest_eq base_wideB checks_wideB j]
theorem narrow_eq (r : Row) (j : Fin 32) : r.narrowMasses j = (narrowList r).getD j 0 := by
  have e : Row.leading = fun x => x - x % 2 ^ (x.log2 + 1 - 57) := funext leading_eq
  have a := rest_eq base_narrowA (e ▸ checks_narrowA : Checks _ _ 63 31 Row.leading narrowA) j
  cases r
  exacts [a, a, a, rest_eq base_narrowB checks_narrowB j]
theorem wide_sum (r : Row) : ∑ m ∈ range 16, (wideList r).getD m 0 = 2 ^ (r.t₁ + 3) ∧ (wideList r).length ≤ 16 := by
  cases r
  exacts [checks_wideA.2, checks_wideA.2, checks_wideA.2, checks_wideB.2]
theorem narrow_sum (r : Row) : ∑ m ∈ range 32, (narrowList r).getD m 0 = 2 ^ 63 ∧ (narrowList r).length ≤ 32 := by
  cases r
  exacts [checks_narrowA.2, checks_narrowA.2, checks_narrowA.2, checks_narrowB.2]

theorem masses : Masses := fun r x =>
  ⟨signed_apply (wide_eq r) (wide_sum r).1 (wide_sum r).2 x, signed_apply (narrow_eq r) (narrow_sum r).1 (narrow_sum r).2 x⟩

end MoulinTables.Moment
