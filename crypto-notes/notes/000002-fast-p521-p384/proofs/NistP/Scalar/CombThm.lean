import NistP.Scalar.Comb
import NistP.Scalar.ScheduleSound
import NistP.Scalar.RecodeSigned
import NistP.Spec.Curve

/-!
# Signed combs: theorems

The recodings, the comb identity, what `Step.Ok` means for each kind of step, and the statement
that a certified schedule computes `[k]G`.
-/
namespace NistP.Sched
open Finset

/-! ## Recodings -/

theorem Recoding.range {r : Recoding} {n k k₀ : ℕ} (h : r.ok n = true) (h0 : k₀ ≤ 1) (hk₀ : k₀ ≤ k)
    (hk : k < n) : r.lo n k₀ ≤ r.x n k ∧ r.x n k ≤ r.hi n k₀ := by
  cases r with
  | odd L =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Recoding.lo, Recoding.hi, Recoding.x, signBits_eq h.2, makeOdd]
    split <;> simp only <;> omega
  | offset c => simp only [Recoding.lo, Recoding.hi, Recoding.x]; omega
  | high L =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Recoding.lo, Recoding.hi, Recoding.x, signBits_eq h.2, makeOddHigh]
    split <;> simp only <;> omega
  | avoid L bad =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hK : (makeOdd n k).1 ≤ n := by unfold makeOdd; split <;> simp only <;> omega
    simp only [Recoding.lo, Recoding.hi, Recoding.x, signBits_eq h.1.2, NistP.avoid]
    split <;> (try simp only) <;> omega
  | triple L p =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hK : (makeOdd n k).1 + 2 * k₀ ≤ n := by unfold makeOdd; split <;> simp only <;> omega
    simp only [Recoding.lo, Recoding.hi, Recoding.x, signBits_eq (show 1 ≤ L by omega)]
    generalize 2 ^ p = q
    generalize 2 ^ (L - 1) = m
    split <;> omega
  | shift L c =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Recoding.lo, Recoding.hi, Recoding.x, Nat.shiftRight_eq_div_pow, pow_one]
    have : 2 ^ L % 2 = 0 := by
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h.1.1.2
      rw [pow_succ]; omega
    split <;> omega

theorem Recoding.goal_eval (r : Recoding) (D : ℤ) (x : ℕ) :
    (r.goal D).eval x = D * (r.goal 1).eval x := by
  cases r with
  | triple L p => by_cases hb : x.testBit p = true <;> simp [Recoding.goal, Goal.eval, hb] <;> ring
  | _ => simp [Recoding.goal, Goal.eval]; ring

private theorem even (L : ℕ) (hL : 1 ≤ L) :
    ∃ m : ℕ, 2 ^ L = 2 * m ∧ 2 ^ (L - 1) = m ∧ (2 : ℤ) ^ L = 2 * m := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hL
  exact ⟨2 ^ L, by ring, by simp, by push_cast; ring⟩

/-- Adding `2 ^ p` turns bit `p`. -/
theorem testBit_add_two_pow (s p : ℕ) : (s + 2 ^ p).testBit p = !s.testBit p := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.add_div_right _ (by positivity)]
  rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ p) with e | e <;> simp [e, Nat.add_mod]

/-- The signs with a tripled digit sum to the odd representative. -/
theorem triple_value {L p K : ℕ} (hp : p + 1 ≤ L) (hK : K % 2 = 1) :
    ((Recoding.triple L p).goal 1).eval
      (if (signBits L K).testBit p then signBits L K + 2 ^ p else signBits L K - 2 ^ p) = K := by
  obtain ⟨m, -, h2, h3⟩ := even L (by omega)
  have hle : 2 ^ p ≤ m := h2 ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : (2 : ℤ) ^ (p + 1) = 2 * ((2 ^ p : ℕ) : ℤ) := by push_cast; ring
  have hs := signBits_eq (show 1 ≤ L by omega) K
  rw [h2] at hs
  simp only [Recoding.goal, Goal.eval, h3, hq]
  split
  · rename_i hb
    simp only [testBit_add_two_pow, hb, Bool.not_true, Bool.false_eq_true, ite_false]
    omega
  · rename_i hb
    have := testBit_add_two_pow (signBits L K - 2 ^ p) p
    rw [Nat.sub_add_cancel (by omega)] at this
    have : (signBits L K - 2 ^ p).testBit p = true := by simp_all
    simp only [this, ite_true]
    omega

/-- STATUS: For each recoding, the multiple that the signs stand for is congruent modulo `n` to `k`,
or to `-k` if the result is to be negated. -/
theorem Recoding.value {r : Recoding} {n k : ℕ} (h : r.ok n = true) (hk : k < n) :
    (n : ℤ) ∣ sgn (r.neg n k) * (r.goal 1).eval (r.x n k) - k := by
  cases r with
  | triple L p =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Recoding.x, Recoding.neg]
    rw [triple_value h.2 (by unfold makeOdd; split <;> simp only <;> omega), makeOdd]
    split
    · exact ⟨0, by simp [sgn]⟩
    · exact ⟨-1, by simp only [sgn]; simp; omega⟩
  | odd L =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨m, -, h2, h3⟩ := even L h.2
    simp only [Recoding.goal, Goal.eval, Recoding.x, Recoding.neg, signBits_eq h.2, makeOdd, h2, h3]
    split
    · exact ⟨0, by simp only [sgn]; simp; omega⟩
    · exact ⟨-1, by simp only [sgn]; simp; omega⟩
  | high L =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨m, -, h2, h3⟩ := even L h.2
    simp only [Recoding.goal, Goal.eval, Recoding.x, Recoding.neg, signBits_eq h.2, makeOddHigh,
      h2, h3]
    split
    · exact ⟨-2, by simp only [sgn]; simp; omega⟩
    · exact ⟨1, by simp only [sgn]; simp; omega⟩
  | avoid L bad =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨m, -, h2, h3⟩ := even L h.1.2
    simp only [Recoding.goal, Goal.eval, Recoding.x, Recoding.neg, signBits_eq h.1.2, h2, h3,
      NistP.avoid, makeOdd]
    by_cases h1 : k % 2 = 1
    · by_cases h4 : k = bad
      · exact ⟨-2, by simp [sgn, h1, ← h4]; omega⟩
      · exact ⟨0, by simp [sgn, h1, h4]; omega⟩
    · by_cases h4 : n - k = bad
      · exact ⟨1, by simp [sgn, h1, h4]; omega⟩
      · exact ⟨-1, by simp [sgn, h1, h4]; omega⟩
  | offset c => exact ⟨0, by simp [Recoding.goal, Goal.eval, Recoding.x, Recoding.neg, sgn]⟩
  | shift L c =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨m, h1, -, h3⟩ := even L h.1.1.2
    simp only [Recoding.goal, Goal.eval, Recoding.x, Recoding.neg, Nat.shiftRight_eq_div_pow,
      pow_one, h1, h3, sgn, Bool.false_eq_true, ite_false] at h ⊢
    split
    · exact ⟨0, by simp; omega⟩
    · exact ⟨-1, by simp; omega⟩

theorem Recoding.possible_x {r : Recoding} {n k k₀ : ℕ} (h : r.ok n = true) (h0 : k₀ ≤ 1)
    (hk₀ : k₀ ≤ k) (hk : k < n) : r.possible n k₀ (r.x n k) = true := by
  cases r with
  | triple L p =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have e : ((Recoding.triple L p).goal 1).eval ((Recoding.triple L p).x n k) = (makeOdd n k).1 :=
      triple_value h.2 (by unfold makeOdd; split <;> simp only <;> omega)
    simp only [Recoding.possible, e, Bool.and_eq_true, decide_eq_true_eq, makeOdd]
    split <;> simp only <;> omega
  | avoid L bad =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨m, -, h2, h3⟩ := even L h.1.2
    have hK : (makeOdd n k).1 + 2 * k₀ ≤ n ∧ (makeOdd n k).1 % 2 = 1 := by
      unfold makeOdd; split <;> simp only <;> omega
    simp only [Recoding.possible, Recoding.goal, Goal.eval, Recoding.x, signBits_eq h.1.2, h2, h3,
      NistP.avoid, neg_zero, ite_self, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    split <;> (try simp only) <;> omega
  | _ => rfl

/-- The form in which code computes the signs: shift, and set the top bit. -/
theorem signBits_eq_or {L K : ℕ} (hL : 1 ≤ L) (hK : K < 2 ^ L) :
    signBits L K = K >>> 1 ||| 2 ^ (L - 1) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have h : K >>> 1 < 2 ^ L := by rw [Nat.shiftRight_eq_div_pow, pow_succ] at *; omega
  have := and_mul_pow_eq_zero h 1
  rw [mul_one] at this
  rw [signBits_eq hL, Nat.add_sub_cancel, or_eq_add_of_and_eq_zero this, Nat.shiftRight_eq_div_pow]

/-- With `c = (2 ^ L - 1 - n) / 2` the `L` signs of `x = k + c` sum to `2 k - n`. -/
theorem sval_half {n k L : ℕ} (hn : n % 2 = 1) (hL : n < 2 ^ L) (hk : k ≤ n) :
    sval (k + (2 ^ L - 1 - n) / 2) (2 ^ L - 1) = 2 * k - n := by
  have h2 : 2 ^ L % 2 = 0 := by
    rcases L with _ | L
    · omega
    · rw [pow_succ]; omega
  rw [sval, Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
  omega

theorem covers_mem {lo hi x : ℕ} {l : List Range}
    (h : covers lo hi (l.map fun R => (R.lo, R.hi)) = true) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ∃ R ∈ l, R.lo ≤ x ∧ x ≤ R.hi := by
  induction l generalizing lo with
  | nil => simp [covers] at h; omega
  | cons R l ih =>
    simp only [List.map_cons, covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hx : x ≤ R.hi
    · exact ⟨R, List.mem_cons_self, by omega, hx⟩
    · obtain ⟨R', h3, h4⟩ := ih h.2 (by omega)
      exact ⟨R', List.mem_cons_of_mem _ h3, h4⟩

/-! ## The comb identity -/

theorem column_eq_sum (x m s j t : ℕ) :
    column x m s j t = ∑ u ∈ range t, signAt x (m + s * u + j) * 2 ^ (m + s * u) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [column, sum_range_succ, ih]; rfl

/-- STATUS: The comb identity: the columns `j < s` of a set of `t` teeth with spacing `s`, weighted by
`2 ^ j`, sum to the signed digits at the `s t` bit positions from `m` on. -/
theorem sum_column (x m s t : ℕ) :
    ∑ j ∈ range s, 2 ^ j * column x m s j t =
      ∑ i ∈ range (s * t), signAt x (m + i) * 2 ^ (m + i) := by
  induction t with
  | zero => simp [column]
  | succ t ih =>
    rw [mul_add, mul_one, sum_range_add, ← ih, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [column, ← add_assoc, signAt]; ring

/-- STATUS: A table lookup in the table of a set of teeth gives the value of the column. -/
theorem combLook_eval {A : Type*} [AddCommGroup A] {H : A} {T : ℕ → ℕ → A} {tab m s t : ℕ}
    (hT : ∀ i < 2 ^ t, T tab i = (combTable m s t).entry i • H) (x j : ℕ) (env : List A) :
    (combLook tab m s t j).eval T x env = column x m s j (t + 1) • H := by
  have hx : Range.Mem ⟨x, x, 0⟩ x := ⟨by simp [Range.ok], le_rfl, le_rfl⟩
  have key : ∀ t, (teethForm ⟨x, x, 0⟩ ((List.range t).map fun u => (2 : ℤ) ^ (m + s * u))
      ((List.range t).map fun u => .bit (m + s * u + j))).eval x = column x m s j t := by
    have app : ∀ (cs : List ℤ) (l : List Sel) c b, cs.length = l.length →
        (teethForm ⟨x, x, 0⟩ (cs ++ [c]) (l ++ [b])).eval x =
          (teethForm ⟨x, x, 0⟩ cs l).eval x + if b.eval x then c else -c := by
      intro cs
      induction cs with
      | nil => rintro (_ | _) c b h <;> simp_all [teethForm, Sel.eval_form hx]
      | cons d cs ih =>
        rintro (_ | ⟨e, l⟩) c b h
        · simp at h
        · simp only [List.cons_append, teethForm, Form.eval_addMul, ih l c b (by simpa using h)]; ring
    intro t
    induction t with
    | zero => simp [teethForm, column]
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        app _ _ _ _ (by simp), ih, column, Sel.eval]
      split <;> ring
  have h := teethForm_eval hx (x.testBit (m + s * t + j)) _ _
    (show ((List.range t).map fun u => Sel.bit (m + s * u + j)).length =
      ((List.range t).map fun u => (2 : ℤ) ^ (m + s * u)).length by simp)
  rw [key] at h
  have hi := index_lt x (x.testBit (m + s * t + j))
    ((List.range t).map fun u => Sel.bit (m + s * u + j))
  simp only [List.length_map, List.length_range] at hi
  simp only [combLook, Step.eval, Sel.eval, hT _ hi, column, h, Table.entry, combTable]
  split
  · congr 1; ring
  · rw [← neg_smul]; congr 1; ring

/-! ## What the steps compute and exclude -/

section Steps
variable {A : Type*} [AddCommGroup A] {T : ℕ → ℕ → A} {x : ℕ} {env : List A}

theorem eval_neg (a) : (Step.neg a).eval T x env = -env.getD a 0 := by
  simp [Step.eval, Step.out, Lin.eval]
theorem eval_dbl (a) : (Step.dbl a).eval T x env = env.getD a 0 + env.getD a 0 := by
  simp [Step.eval, Step.out, Lin.eval, two_smul]
theorem eval_add (a b z) : (Step.add a b z).eval T x env = env.getD a 0 + env.getD b 0 := by
  simp [Step.eval, Step.out, Lin.eval]
theorem eval_sub (a b z) : (Step.sub a b z).eval T x env = env.getD a 0 - env.getD b 0 := by
  simp [Step.eval, Step.out, Lin.eval, sub_eq_add_neg]
theorem eval_dblAdd (r t o z) :
    (Step.dblAdd r t o z).eval T x env = env.getD r 0 + env.getD r 0 + env.getD t 0 := by
  simp [Step.eval, Step.out, Lin.eval, two_smul]
theorem eval_add3 (a b c z) :
    (Step.add3 a b c z).eval T x env = env.getD a 0 + env.getD b 0 + env.getD c 0 := by
  simp [Step.eval, Step.out, Lin.eval, add_assoc]
theorem eval_col (r a b z) : (Step.col r a b z).eval T x env =
    (env.getD r 0 + env.getD a 0) + (env.getD r 0 + env.getD b 0) := by
  simp only [Step.eval, Step.out, Lin.eval, two_smul, one_smul]; abel

theorem addOk_iff {P Q : A} : AddOk P Q ↔ P ≠ 0 ∧ Q ≠ 0 ∧ P - Q ≠ 0 ∧ P + Q ≠ 0 :=
  ⟨fun h => ⟨h.1, h.2, sub_ne_zero.2 h.3, h.add_ne⟩,
    fun h => ⟨h.1, h.2.1, sub_ne_zero.1 h.2.2.1, fun e => h.2.2.2 (by rw [e, neg_add_cancel])⟩⟩

theorem ok_dbl (a) : (Step.dbl a).Ok T x env ↔ env.getD a 0 + env.getD a 0 ≠ 0 := by
  simp [Step.Ok, Step.forbid, Step.mayVanish, eval_dbl]

theorem ok_add (a b) : (Step.add a b).Ok T x env ↔ AddOk (env.getD a 0) (env.getD b 0) := by
  simp [Step.Ok, Step.forbid, Step.mayVanish, eval_add, Lin.eval, addOk_iff, sub_eq_add_neg,
    and_assoc]

theorem ok_sub (a b) : (Step.sub a b).Ok T x env ↔ AddOk (env.getD a 0) (env.getD b 0) := by
  simp only [Step.Ok, Step.forbid, Step.mayVanish, eval_sub, Lin.eval, addOk_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_smul, add_zero, forall_const]
  tauto

/-- A last addition: the operands may be opposite. -/
theorem ok_add_last (a b) : (Step.add a b true).Ok T x env ↔
    env.getD a 0 ≠ 0 ∧ env.getD b 0 ≠ 0 ∧ env.getD a 0 ≠ env.getD b 0 := by
  simp [Step.Ok, Step.forbid, Step.mayVanish, Lin.eval, ← sub_eq_add_neg, sub_eq_zero]

theorem ok_dblAdd (r t) :
    (Step.dblAdd r t).Ok T x env ↔ DblAddOk (env.getD r 0) (env.getD t 0) := by
  have : ∀ P Q : A, DblAddOk P Q ↔ AddOk P Q ∧ P + P + Q ≠ 0 :=
    fun P Q => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  simp [Step.Ok, Step.forbid, Step.mayVanish, eval_dblAdd, Lin.eval, this, addOk_iff,
    sub_eq_add_neg, and_assoc]

/-- `2 R + T` by a formula that allows `T = -R`. -/
theorem ok_dblAdd_opp (r t) : (Step.dblAdd r t true).Ok T x env ↔
    env.getD r 0 ≠ 0 ∧ env.getD t 0 ≠ 0 ∧ env.getD r 0 ≠ env.getD t 0 ∧
      env.getD r 0 + env.getD r 0 + env.getD t 0 ≠ 0 := by
  simp [Step.Ok, Step.forbid, Step.mayVanish, eval_dblAdd, Lin.eval, ← sub_eq_add_neg,
    sub_eq_zero, and_assoc]

theorem ok_add3 (a b c) : (Step.add3 a b c).Ok T x env ↔
    AddOk (env.getD a 0) (env.getD b 0) ∧ AddOk (env.getD a 0 + env.getD b 0) (env.getD c 0) := by
  simp only [Step.Ok, Step.forbid, Step.mayVanish, eval_add3, Lin.eval, addOk_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_smul, add_zero, forall_const,
    neg_smul, sub_eq_add_neg, add_assoc]
  tauto

theorem ok_col (r a b) : (Step.col r a b).Ok T x env ↔
    AddOk (env.getD r 0) (env.getD a 0) ∧ AddOk (env.getD r 0) (env.getD b 0) ∧
      AddOk (env.getD r 0 + env.getD a 0) (env.getD r 0 + env.getD b 0) := by
  simp only [Step.Ok, Step.forbid, Step.mayVanish, eval_col, Lin.eval, addOk_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_smul, add_zero, forall_const,
    neg_smul, ← sub_eq_add_neg, add_sub_add_left_eq_sub]
  tauto

theorem run_eq_append (ss : List Step) (env : List A) :
    ∃ l, run T x env ss = env ++ l ∧ l.length = ss.length := by
  induction ss generalizing env with
  | nil => exact ⟨[], by simp [run], rfl⟩
  | cons s ss ih =>
    obtain ⟨l, h1, h2⟩ := ih (env ++ [s.eval T x env])
    exact ⟨s.eval T x env :: l, by simp [run, h1], by simp [h2]⟩

theorem run_step (ss : List Step) (env : List A) {i : ℕ} {s : Step} (h : ss[i]? = some s) :
    (run T x env ss).getD (env.length + i) 0 =
        s.eval T x ((run T x env ss).take (env.length + i)) ∧
      (Safe T x env ss → s.Ok T x ((run T x env ss).take (env.length + i))) := by
  induction ss generalizing env i with
  | nil => simp at h
  | cons s' ss ih =>
    cases i with
    | zero =>
      obtain rfl : s' = s := by simpa using h
      obtain ⟨l, h1, -⟩ := run_eq_append (T := T) (x := x) ss (env ++ [s'.eval T x env])
      simp only [run, h1, add_zero, List.append_assoc, List.take_left']
      exact ⟨by simp, fun h => h.1⟩
    | succ i =>
      have := ih (env ++ [s'.eval T x env]) (i := i) (by simpa using h)
      rw [List.length_append, List.length_singleton, add_assoc, add_comm 1 i] at this
      exact ⟨this.1, fun h => this.2 h.2⟩

/-- Register `i` is the value of step `i` on the registers before it, and in a safe schedule that
step is not exceptional. -/
theorem Schedule.step_spec {S : Schedule} {i : ℕ} {s : Step} (h : S.steps[i]? = some s) :
    let regs := run T x [] S.steps
    regs.getD i 0 = s.eval T x (regs.take i) ∧ (S.Safe T x → s.Ok T x (regs.take i)) := by
  simpa [Schedule.Safe] using run_step (T := T) (x := x) S.steps [] h

end Steps

/-! ## Fixed-base multiplication -/

/-- STATUS: For a certified schedule, with tables of multiples of a point `H` of order `n` with
`D H = G`, and every `k₀ ≤ k < n`: with the group law for every step the result is `[k]G` (after the
final conditional negation), and no step is exceptional unless the recoded scalar is listed. -/
theorem Certified.sound {A : Type*} [AddCommGroup A] {S : Schedule} {n : ℕ} {r : Recoding} {D : ℤ}
    {k₀ : ℕ} {E : List ℕ} (h : Certified S n r D k₀ E) {G H : A} (hH : addOrderOf H = n)
    (hG : D • H = G) {T : ℕ → ℕ → A} (hT : S.TablesOk H T) {k : ℕ} (hk₀ : k₀ ≤ k) (hk : k < n) :
    sgn (r.neg n k) • S.result T (r.x n k) = k • G ∧ (r.x n k ∉ E → S.Safe T (r.x n k)) := by
  obtain ⟨l, E', h1, hE', h2⟩ := h.ranges
  obtain ⟨h3, h4⟩ := Recoding.range h.ok h.k₀_le hk₀ hk
  obtain ⟨R, hR, h5, h6⟩ := covers_mem h1 h3 h4
  obtain ⟨h7, h8⟩ := Schedule.accepts_sound (h2 R hR) hH hT h5 h6
  refine ⟨?_, fun hE => h8 fun hm => hE ((List.mem_append.1 hm).resolve_right fun hm => ?_)⟩
  swap
  · simpa [Recoding.possible_x h.ok h.k₀_le hk₀ hk] using List.all_eq_true.1 hE' _ hm
  have := Dvd.dvd.mul_left (Recoding.value h.ok hk) D
  rw [← hH, addOrderOf_dvd_iff_zsmul_eq_zero, hH] at this
  rw [h7, Recoding.goal_eval, ← hG, ← natCast_zsmul, ← mul_smul, ← mul_smul, ← sub_eq_zero, ← sub_smul, ← this]
  congr 1; ring

/-- What a schedule for `[k]G` on the curve `C` has to satisfy: for tables of multiples of
`H = G / D` and all `k₀ ≤ k < n` the result is `[k]G`, and no step is exceptional unless `k` is
recoded to a member of `E`. -/
def FixedBase (C : Curve) (S : Schedule) (r : Recoding) (D : ℤ) (k₀ : ℕ) (E : List ℕ) : Prop :=
  ∀ (H : C.Point) (T : ℕ → ℕ → C.Point), D • H = C.G → S.TablesOk H T →
    ∀ k, k₀ ≤ k → k < C.n →
      sgn (r.neg C.n k) • S.result T (r.x C.n k) = k • C.G ∧
        (r.x C.n k ∉ E → S.Safe T (r.x C.n k))

theorem Certified.fixedBase (C : Curve) {S : Schedule} {r : Recoding} {D : ℤ} {k₀ : ℕ}
    {E : List ℕ} (h : Certified S C.n r D k₀ E) : FixedBase C S r D k₀ E :=
  fun _ _ hG hT _ hk₀ hk =>
    h.sound (C.addOrderOf_eq (by rintro rfl; exact C.G_ne_zero (by rw [← hG]; exact zsmul_zero D))) hG hT
      hk₀ hk

/-- The same for a variable base: the tables hold multiples of any finite point `P`. -/
def VariableBase (C : Curve) (S : Schedule) (r : Recoding) (k₀ : ℕ) (E : List ℕ) : Prop :=
  ∀ (P : C.Point) (T : ℕ → ℕ → C.Point), P ≠ 0 → S.TablesOk P T →
    ∀ k, k₀ ≤ k → k < C.n →
      sgn (r.neg C.n k) • S.result T (r.x C.n k) = k • P ∧
        (r.x C.n k ∉ E → S.Safe T (r.x C.n k))

theorem Certified.variableBase (C : Curve) {S : Schedule} {r : Recoding} {k₀ : ℕ}
    {E : List ℕ} (h : Certified S C.n r 1 k₀ E) : VariableBase C S r k₀ E :=
  fun _ _ hP hT _ hk₀ hk => h.sound (C.addOrderOf_eq hP) (one_smul _ _) hT hk₀ hk

end NistP.Sched
