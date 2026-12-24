import MoulinCores.Proof.Rate.Spread
import Common.Smoothing.Proof.Compute

/-! # The outcomes of a sum of signs, counted -/
namespace MoulinCores.Rate
open Common Finset Common.Smoothing

/-- `∑ l_i F i`. -/
noncomputable def dot : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | x :: l, F => x * F 0 + dot l fun i => F (i + 1)
def addL : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | x :: l, y :: m => (x + y) :: addL l m
theorem dot_addL : ∀ (l m : List ℕ) (F : ℕ → ℝ), dot (addL l m) F = dot l F + dot m F
  | [], _, _ => by simp [addL, dot]
  | _ :: _, [], _ => by simp [addL, dot]
  | x :: l, y :: m, F => by simp only [addL, dot, dot_addL l m]; push_cast; ring
theorem dot_shift (w : ℕ) (l : List ℕ) (F : ℕ → ℝ) : dot (List.replicate w 0 ++ l) F = dot l fun i => F (i + w) := by
  induction w generalizing F with
  | zero => rfl
  | succ w ih => simp only [List.replicate_succ, List.cons_append, dot, ih, Nat.cast_zero, zero_mul, zero_add, add_assoc]
def step (l : List ℕ) (w : ℕ) : List ℕ := addL l (List.replicate w 0 ++ l)
/-- The number of choices of signs for each total. -/
def counts : List ℕ → List ℕ
  | [] => [1]
  | w :: ws => step (counts ws) w
theorem spread_counts (u : ℝ) (Φ : ℝ → ℝ) : ∀ (ws : List ℕ) (a : ℝ), spread (ws.map fun w : ℕ => u * w) Φ a * 2 ^ ws.length =
    dot (counts ws) fun i => Φ (a + u * (2 * i - ws.sum))
  | [], a => by simp [spread, counts, dot]
  | w :: ws, a => by
    have e1 := spread_counts u Φ ws (a + u * w)
    have e2 := spread_counts u Φ ws (a - u * w)
    simp only [List.map_cons, spread, List.length_cons, counts, step, dot_addL, dot_shift, List.sum_cons]
    rw [pow_succ, show ∀ x y z : ℝ, (x + y) / 2 * (z * 2) = y * z + x * z by intros; ring, e1, e2]
    congr 2 <;> funext i <;> congr 1 <;> push_cast <;> ring

/-- Evaluates a list and passes it on, reversed. -/
def pass {α : Type} : List ℕ → List ℕ → (List ℕ → α) → α
  | [], acc, k => k acc
  | x :: l, acc, k => force x fun v => pass l (v :: acc) k
theorem pass_eq {α : Type} : ∀ (l acc : List ℕ) (k : List ℕ → α), pass l acc k = k (l.reverse ++ acc)
  | [], _, _ => rfl
  | x :: l, acc, k => by simp [pass, force_eq, pass_eq l]
def run : List ℕ → List ℕ → (List ℕ → Bool) → Bool
  | [], l, k => k l
  | w :: ws, l, k => match pass (step l w) [] fun l' => pass l' [] id with
    | [] => run ws [] k
    | x :: t => run ws (x :: t) k
theorem run_eq : ∀ (ws l : List ℕ) (k : List ℕ → Bool), run ws l k = k (ws.foldl step l)
  | [], _, _ => rfl
  | w :: ws, l, k => by
    simp only [run, pass_eq, run_eq ws, List.append_nil, List.reverse_reverse, id, List.foldl_cons]
    cases step l w <;> rfl
theorem counts_eq (ws : List ℕ) : counts ws = ws.reverse.foldl step [1] := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [counts, ih]
/-- Sums `l_i u_i`, tests each index, and compares with a bound. -/
def check (u : ℕ → ℕ) (ok : ℕ → Bool) (bound : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, acc => decide (acc ≤ bound)
  | x :: l, i, acc => ok i && force (acc + x * u i) fun a => force (i + 1) fun j => check u ok bound l j a
theorem check_sound {u : ℕ → ℕ} {ok : ℕ → Bool} {bound : ℕ} {F : ℕ → ℝ} (h : ∀ j, ok j → F j ≤ u j) :
    ∀ (l : List ℕ) (i acc : ℕ), check u ok bound l i acc = true → acc + dot l (fun j => F (j + i)) ≤ bound
  | [], _, _, e => by simpa [check, dot] using e
  | x :: l, i, acc, e => by
    simp only [check, force_eq, Bool.and_eq_true] at e
    have := check_sound h l _ _ e.2
    have b := mul_le_mul_of_nonneg_left (h i e.1) (Nat.cast_nonneg (α := ℝ) x)
    simp only [dot, zero_add, add_assoc, add_comm 1 i]
    push_cast at this
    linarith

/-! ## A bound on `exp (β (c + √(x² + b)))` in integers -/
/-- An integer at or above `√X`. -/
def rootAbove (X : ℕ) : ℕ := force (rootBelow 2 X 20 0 + 1) fun r => if X ≤ r * r then r else X
theorem le_rootAbove (X : ℕ) : √(X : ℝ) ≤ rootAbove X := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg _), rootAbove, force_eq]
  split_ifs with h
  · exact_mod_cast h.trans_eq (sq _).symm
  · exact_mod_cast Nat.le_self_pow two_ne_zero X
/-- A quarter of the exponent, in units of `2^-40`, at the total `256 (2 i - S)`. The tilt is `L/100`. -/
def quarter (L c b S i : ℕ) : ℕ :=
  2 ^ 40 * 784 * L * (c + rootAbove (65536 * (if S ≤ 2 * i then 2 * i - S else S - 2 * i) ^ 2 + b)) / (400 * 8373633) + 1
def taylor (z : ℕ) : ℕ := 600 * 2 ^ 200 + 600 * z * 2 ^ 160 + 300 * z ^ 2 * 2 ^ 120 + 100 * z ^ 3 * 2 ^ 80 + 25 * z ^ 4 * 2 ^ 40 + 6 * z ^ 5
theorem exp_le_taylor {y : ℝ} {z : ℕ} (hy : y ≤ 4 * (z / 2 ^ 40)) (hz : z ≤ 2 ^ 40) :
    Real.exp y * (600 * 2 ^ 200) ^ 4 ≤ (taylor z ^ 4 : ℕ) := by
  have z0 : (0 : ℝ) ≤ z / 2 ^ 40 := by positivity
  have z1 : (z : ℝ) / 2 ^ 40 ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hz)
  have t := Real.exp_bound' z0 z1 (n := 5) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at t
  have e : Real.exp (z / 2 ^ 40) * (600 * 2 ^ 200) ≤ taylor z := by
    refine (mul_le_mul_of_nonneg_right t (by positivity)).trans_eq ?_
    unfold taylor; push_cast; field_simp; ring
  calc Real.exp y * (600 * 2 ^ 200) ^ 4 ≤ Real.exp (z / 2 ^ 40) ^ 4 * (600 * 2 ^ 200) ^ 4 := by
        rw [← Real.exp_nat_mul]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by exact_mod_cast hy)) (by positivity)
    _ ≤ _ := by rw [← mul_pow, Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) e 4
/-- The function whose mean is bounded. -/
noncomputable def bowl (L c b : ℕ) (x : ℝ) : ℝ := Real.exp (784 * (L / 100) * (c + √(x ^ 2 + b)) / 8373633)
theorem bowl_le (L c b S i : ℕ) (h : quarter L c b S i ≤ 2 ^ 40) :
    bowl L c b (256 * (2 * i - S)) * (600 * 2 ^ 200) ^ 4 ≤ (taylor (quarter L c b S i) ^ 4 : ℕ) := by
  refine exp_le_taylor ?_ h
  have e : (256 * (2 * i - S) : ℝ) ^ 2 + b = ((65536 * (if S ≤ 2 * i then 2 * i - S else S - 2 * i) ^ 2 + b : ℕ) : ℝ) := by
    split_ifs with c
    · push_cast [Nat.cast_sub c]; ring
    · push_cast [Nat.cast_sub (le_of_not_ge c)]; ring
  rw [e, quarter]
  have r := le_rootAbove (65536 * (if S ≤ 2 * i then 2 * i - S else S - 2 * i) ^ 2 + b)
  generalize rootAbove _ = s at r ⊢
  generalize √_ = x at r ⊢
  have d := Nat.lt_mul_div_succ (2 ^ 40 * 784 * L * (c + s)) (show 0 < 400 * 8373633 by norm_num)
  generalize 2 ^ 40 * 784 * L * (c + s) / (400 * 8373633) + 1 = z at d ⊢
  have d' : (2 : ℝ) ^ 40 * 784 * L * (c + s) ≤ 400 * 8373633 * z := by exact_mod_cast d.le
  have : (L : ℝ) * x ≤ L * s := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by norm_num)]
  norm_num at d' ⊢
  nlinarith
/-- The test that the mean of `bowl` over the signs `256 w` is at most `M/10000`. -/
def meanBelow (L c b M : ℕ) (ws : List ℕ) : Bool :=
  force ws.sum fun S => run ws.reverse [1] fun l => check (fun i => force (quarter L c b S i) fun z => taylor z ^ 4 * 10000)
    (fun i => decide (quarter L c b S i ≤ 2 ^ 40)) (M * 2 ^ ws.length * (600 * 2 ^ 200) ^ 4) l 0 0
theorem meanBelow_sound {L c b M : ℕ} {ws : List ℕ} (h : meanBelow L c b M ws = true) :
    spread (ws.map fun w : ℕ => 256 * w) (bowl L c b) 0 ≤ M / 10000 := by
  simp only [meanBelow, force_eq, run_eq, ← counts_eq] at h
  have s := check_sound (F := fun i => bowl L c b (256 * (2 * i - (ws.sum : ℕ))) * (600 * 2 ^ 200) ^ 4 * 10000) (fun j hj => by
    rw [Nat.cast_mul]
    exact mul_le_mul (bowl_le L c b _ j (of_decide_eq_true hj)) (by norm_num) (by norm_num) (Nat.cast_nonneg _)) _ _ _ h
  have lin : ∀ (l : List ℕ) (F : ℕ → ℝ) (k : ℝ), dot l (fun i => F i * k) = dot l F * k := fun l => by
    induction l with
    | nil => simp [dot]
    | cons x l ih => intro F k; simp only [dot, ih]; ring
  have e := spread_counts 256 (bowl L c b) ws 0
  simp only [zero_add, add_zero, Nat.cast_zero, lin] at e s
  rw [← e] at s
  push_cast at s
  generalize spread _ _ _ = y at s ⊢
  have K : (0 : ℝ) < 2 ^ ws.length * (600 * 2 ^ 200) ^ 4 := by positivity
  rw [le_div_iff₀ (by norm_num)]
  exact le_of_mul_le_mul_right (by linarith) K

/-- The weights, in units of 256: 49 low parts of `t`, the remainders of `n` terms, and one more term with the rounding. -/
def weights (n : ℕ) : List ℕ := (List.replicate 49 [8, 4, 2, 1, 1]).flatten ++ ((List.replicate n [4, 2, 2]).flatten ++ [8, 4, 2, 2])
theorem below_large : meanBelow 16 407 2842670 12620 (weights 16) = true := by decide +kernel
theorem below_alone : meanBelow 14 401 19196606 12347 (weights 12) = true := by decide +kernel

end MoulinCores.Rate
