import ExactSeeds.Statement.Values
/-! # Binomial tails for sets of independent places -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Polynomial
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The chance of the set `S` if each place joins it with chance `r`, independently. -/
def setWeight (r : ℝ) (S : Finset ι) : ℝ := r ^ #S * (1 - r) ^ (Fintype.card ι - #S)
/-- The chance of more than `c` successes in `m` independent trials. -/
def tail (m c : ℕ) (r : ℝ) : ℝ := 1 - ∑ k ∈ range (c + 1), (m.choose k : ℝ) * r ^ k * (1 - r) ^ (m - k)

omit [DecidableEq ι] in
theorem setWeight_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (S : Finset ι) : 0 ≤ setWeight r S :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)

/-- The generating polynomial of the number of members of `T` in the random set. -/
theorem sum_setWeight_poly (r : ℝ) (T : Finset ι) :
    ∑ S : Finset ι, C (setWeight r S) * X ^ #(S ∩ T) = (C r * X + C (1 - r)) ^ #T := by
  have h := Finset.prod_add (fun i => C r * (if i ∈ T then (X : ℝ[X]) else 1)) (fun _ => C (1 - r)) (univ : Finset ι)
  have hl : ∏ i : ι, (C r * (if i ∈ T then (X : ℝ[X]) else 1) + C (1 - r)) = (C r * X + C (1 - r)) ^ #T := by
    have : ∀ i : ι, (C r * (if i ∈ T then (X : ℝ[X]) else 1) + C (1 - r)) =
        if i ∈ T then C r * X + C (1 - r) else 1 := by
      intro i
      split_ifs
      · rfl
      · rw [mul_one, ← C_add]; simp
    simp only [this]
    rw [Finset.prod_ite_mem, univ_inter, prod_const]
  rw [← hl, h, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_const, prod_const, Finset.prod_ite_mem, prod_const, card_univ_diff, setWeight, C_mul, C_pow,
    C_pow]
  ring

/-- The number of members of `T` in the random set is binomial. -/
theorem sum_setWeight_eq (r : ℝ) (T : Finset ι) (k : ℕ) :
    ∑ S : Finset ι with #(S ∩ T) = k, setWeight r S = ((#T).choose k : ℝ) * r ^ k * (1 - r) ^ (#T - k) := by
  have h := congrArg (fun p => coeff p k) (sum_setWeight_poly r T)
  simp only [finset_sum_coeff, coeff_C_mul_X_pow] at h
  rw [sum_filter]
  have h2 : ((C r * X + C (1 - r)) ^ #T).coeff k = ((#T).choose k : ℝ) * r ^ k * (1 - r) ^ (#T - k) := by
    rw [add_pow, finset_sum_coeff]
    have : ∀ m, ((C r * X) ^ m * C (1 - r) ^ (#T - m) * ((#T).choose m : ℝ[X])).coeff k =
        if k = m then ((#T).choose m : ℝ) * r ^ m * (1 - r) ^ (#T - m) else 0 := by
      intro m
      have : (C r * X) ^ m * C (1 - r) ^ (#T - m) * ((#T).choose m : ℝ[X]) =
          C (((#T).choose m : ℝ) * r ^ m * (1 - r) ^ (#T - m)) * X ^ m := by
        rw [C_mul, C_mul, C_pow, C_pow, map_natCast]; ring
      rw [this, coeff_C_mul_X_pow]
    simp only [this, sum_ite_eq, mem_range]
    split_ifs with hk
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [← h2, ← h]
  exact sum_congr rfl fun S _ => by simp only [eq_comm]

theorem sum_setWeight (r : ℝ) : ∑ S : Finset ι, setWeight r S = 1 := by
  have h := sum_setWeight_eq r (∅ : Finset ι) 0
  simpa using h

/-- The chance that `T` holds more than `c` members of the random set. -/
theorem sum_setWeight_gt (r : ℝ) (T : Finset ι) (c : ℕ) :
    ∑ S : Finset ι with c < #(S ∩ T), setWeight r S = tail #T c r := by
  have h := sum_filter_add_sum_filter_not (univ : Finset (Finset ι)) (fun S => c < #(S ∩ T)) (setWeight r)
  rw [sum_setWeight] at h
  have h2 : ∑ S : Finset ι with ¬ c < #(S ∩ T), setWeight r S =
      ∑ k ∈ range (c + 1), ∑ S : Finset ι with #(S ∩ T) = k, setWeight r S := by
    rw [← sum_fiberwise_of_maps_to (t := range (c + 1)) (g := fun S => #(S ∩ T))
      (fun S hS => by simp only [mem_filter, mem_range] at hS ⊢; omega)]
    refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_range] at hk ⊢
    omega
  simp only [sum_setWeight_eq] at h2
  rw [tail, ← h2]
  linarith

/-- The chance of the event `P`. -/
def setMass (r : ℝ) (P : Finset ι → Prop) : ℝ := ∑ S : Finset ι with P S, setWeight r S

theorem setMass_gt (r : ℝ) (T : Finset ι) (c : ℕ) : setMass r (fun S => c < #(S ∩ T)) = tail #T c r := by
  rw [← sum_setWeight_gt, setMass]
  congr

omit [DecidableEq ι] in
theorem setMass_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (P : Finset ι → Prop) : 0 ≤ setMass r P :=
  sum_nonneg fun S _ => setWeight_nonneg h0 h1 S

theorem setMass_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (P : Finset ι → Prop) : setMass r P ≤ 1 := by
  rw [← sum_setWeight (ι := ι) r]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => setWeight_nonneg h0 h1 S

omit [DecidableEq ι] in
/-- A larger event has a larger chance. -/
theorem setMass_mono {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {P Q : Finset ι → Prop} (h : ∀ S, P S → Q S) :
    setMass r P ≤ setMass r Q :=
  sum_le_sum_of_subset_of_nonneg (fun S hS => by simp only [mem_filter, mem_univ, true_and] at hS ⊢; exact h S hS)
    fun S _ _ => setWeight_nonneg h0 h1 S

omit [DecidableEq ι] in
/-- The union bound for two events. -/
theorem setMass_or {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (P Q : Finset ι → Prop) :
    setMass r (fun S => P S ∨ Q S) ≤ setMass r P + setMass r Q := by
  simp only [setMass, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have := setWeight_nonneg h0 h1 S
  by_cases hP : P S <;> by_cases hQ : Q S <;> simp [hP, hQ, this]

omit [DecidableEq ι] in
/-- The union bound over a list of events. -/
theorem setMass_list {α : Type} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (l : List α) (P : α → Finset ι → Prop)
    (b : α → ℝ) (hb : ∀ x ∈ l, setMass r (P x) ≤ b x) : setMass r (fun S => ∃ x ∈ l, P x S) ≤ (l.map b).sum := by
  induction l with
  | nil => simp [setMass]
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons]
    refine le_trans (setMass_mono h0 h1 (Q := fun S => P x S ∨ ∃ y ∈ l, P y S) fun S hS => by simpa using hS) ?_
    exact (setMass_or h0 h1 _ _).trans (add_le_add (hb x (by simp)) (ih fun y hy => hb y (by simp [hy])))

/-! ## Tails in whole numbers -/

/-- `b ^ m` times the chance of at most `c` successes in `m` trials, each of chance `a / b`. -/
def lowCount (a b m c : ℕ) : ℕ :=
  ∑ k ∈ range (c + 1), m.descFactorial k / k.factorial * a ^ k * (b - a) ^ (m - k)
/-- The tail in units of `2^-100`, rounded up. -/
def tailUp (a b m c : ℕ) : ℕ := (b ^ m - lowCount a b m c) * 2 ^ 100 / b ^ m + 1

theorem delta_tail_eq {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) (m c : ℕ) :
    tail m c (a / b) = 1 - (lowCount a b m c : ℝ) / (b : ℝ) ^ m := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  rw [tail, lowCount, Nat.cast_sum, sum_div]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← Nat.choose_eq_descFactorial_div_factorial]
  by_cases hk : k ≤ m
  · have h1 : (1 : ℝ) - a / b = (b - a) / b := by field_simp
    have h2 : (b : ℝ) ^ m = b ^ k * b ^ (m - k) := by rw [← pow_add]; congr 1; omega
    rw [h1, h2, div_pow, div_pow]
    push_cast [Nat.cast_sub hab]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem tail_le_of {a b m c t : ℕ} (hb : 0 < b) (hab : a ≤ b)
    (h : b ^ m * 2 ^ 100 ≤ t * b ^ m + lowCount a b m c * 2 ^ 100) : tail m c (a / b) ≤ t / 2 ^ 100 := by
  have hp : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  have h' : (b : ℝ) ^ m * 2 ^ 100 ≤ t * (b : ℝ) ^ m + lowCount a b m c * 2 ^ 100 := by exact_mod_cast h
  rw [delta_tail_eq hb hab, le_div_iff₀ (by positivity), one_sub_div hp.ne', div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith

theorem lt_tail_of {a b m c t : ℕ} (hb : 0 < b) (hab : a ≤ b)
    (h : t * b ^ m + lowCount a b m c * 2 ^ 100 < b ^ m * 2 ^ 100) : t / 2 ^ 100 < tail m c (a / b) := by
  have hp : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  have h' : t * (b : ℝ) ^ m + lowCount a b m c * 2 ^ 100 < (b : ℝ) ^ m * 2 ^ 100 := by exact_mod_cast h
  rw [delta_tail_eq hb hab, div_lt_iff₀ (by positivity), one_sub_div hp.ne', div_mul_eq_mul_div, lt_div_iff₀ hp]
  linarith

theorem tail_le_tailUp {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) (m c : ℕ) :
    tail m c (a / b) ≤ tailUp a b m c / 2 ^ 100 := by
  refine tail_le_of hb hab ?_
  have hp : 0 < b ^ m := by positivity
  have h1 := Nat.lt_div_mul_add (a := (b ^ m - lowCount a b m c) * 2 ^ 100) hp
  have h2 : b ^ m * 2 ^ 100 ≤ (b ^ m - lowCount a b m c) * 2 ^ 100 + lowCount a b m c * 2 ^ 100 := by
    rw [← add_mul]; exact Nat.mul_le_mul_right _ le_tsub_add
  rw [tailUp, add_mul, one_mul]
  omega
end ExactSeeds.Proof
