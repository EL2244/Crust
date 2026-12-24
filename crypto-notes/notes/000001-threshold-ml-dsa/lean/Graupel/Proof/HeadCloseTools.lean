import Graupel.Proof.HeadCloseCount
import Graupel.Proof.HeadCloseFix
open Graupel.Rejection
namespace Graupel.Proof.Head.Count
open Finset Real
open Graupel.Proof.Head.Fix

noncomputable def tot (l : List ℕ) : ℕ → ℕ := List.rec (fun a => a) (fun n _ k a => force (Nat.add a n) k) l
theorem tot_eq (l : List ℕ) : ∀ a, tot l a = a + l.sum := by
  induction l with
  | nil => intro a; rfl
  | cons n l ih => intro a; show force (a + n) (tot l) = _; rw [force_eq, ih, List.sum_cons, add_assoc]
theorem value_range (n : ℕ) (f : ℕ → ℕ) (x : ℝ) :
    value ((List.range n).map f) x = ∑ j ∈ range n, (f j : ℝ) / 2 ^ 128 * x ^ j := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show _ + x * value _ x = _
    rw [ih, sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
    congr 1; exact sum_congr rfl fun j _ => by simp only [Function.comp, pow_succ]; ring
def expOk (y : ℚ) (a : ℕ) : Bool := decide (0 ≤ y ∧ y ≤ 1 / 2 ^ 19 ∧
  a + 1 / 4 ≤ (∑ i ∈ range 8, (-y) ^ i / i.factorial) * 2 ^ 128 ∧ (∑ i ∈ range 8, (-y) ^ i / i.factorial) * 2 ^ 128 ≤ a + 2)
theorem exp_fits {y : ℚ} {a : ℕ} (h : expOk y a = true) : Fits a 3 (exp (-y)) := by
  obtain ⟨h0, h1, h2, h3⟩ := of_decide_eq_true h
  have k0 : (0 : ℝ) ≤ y := by exact_mod_cast h0
  have k1 : (y : ℝ) ≤ 1 / 2 ^ 19 := by have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; linarith
  have k2 := (Rat.cast_le (K := ℝ)).2 h2
  have k3 := (Rat.cast_le (K := ℝ)).2 h3
  push_cast at k2 k3
  have b := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg k0]; linarith) (n := 8) (by norm_num)
  rw [abs_neg, abs_of_nonneg k0] at b
  have p : (y : ℝ) ^ 8 ≤ (1 / 2 ^ 19) ^ 8 := pow_le_pow_left₀ k0 k1 8
  norm_num [Nat.factorial] at b p
  have c := abs_le.1 b
  norm_num [Nat.factorial] at k2 k3
  constructor <;> linarith [c.1, c.2]

noncomputable def tableOf (G n B c : ℕ) : List ℕ :=
  digits B c 14 (Nat.mod (Nat.shiftRight (G ^ n) (B * (339 * n))) (Nat.shiftLeft 1 (B * 2 ^ 14))) []
noncomputable def table (n B c : ℕ) : List ℕ := tableOf (gen B) n B c
def whole (n c : ℕ) (C : ℚ) (cs : List ℤ) (r : ℕ) : ℤ := ⌊591361 ^ n / 2 ^ c * C * co cs r⌋
def Ok (n A : ℕ) (cs : List ℤ) (B c : ℕ) (C : ℚ) (q1 q w1 w : ℕ) (P N : List ℕ) : Prop :=
  591361 ^ n < 2 ^ B ∧ 2 ^ (c + 127) ≤ 591361 ^ n ∧ 17365 ≤ A ∧ 0 < C ∧ C * ∑ r ∈ range 11, |co cs r| ≤ 1 ∧
  1 - 1 / 10 ^ 20 ≤ C ^ 2 * (3.14159265358979323846 * natUnits / A) ∧
  C ^ 2 * (3.14159265358979323847 * natUnits / A) ≤ 1 + 1 / 10 ^ 20 ∧
  expOk (A * 123 / (128 * natUnits)) q1 = true ∧ expOk (2 * (A * 123 / (128 * natUnits))) q = true ∧
  expOk (A / (128 * natUnits)) w1 = true ∧ expOk (2 * (A / (128 * natUnits))) w = true ∧
  P = (List.range 11).map (fun r => (whole n c C cs r).toNat) ∧ N = (List.range 11).map (fun r => (-whole n c C cs r).toNat) ∧
  P.sum ≤ 2 ^ 128 ∧ N.sum ≤ 2 ^ 128
instance (n A cs B c C q1 q w1 w P N) : Decidable (Ok n A cs B c C q1 q w1 w P N) := by unfold Ok; infer_instance
noncomputable def sums (n c q1 q w1 w : ℕ) (P N l : List ℕ) (top : ℕ) : Bool :=
  Nat.ble (loop P N q w l (2 ^ 128) q1 (2 ^ 128) w1 0) top &&
  Nat.ble (591361 ^ n + (l.headD 0 + 1) * 2 ^ c) ((2 * tot l 0 + 2 ^ 60) * 2 ^ c)

/-- The five numbers of `loop` and the sum of `tot`. -/
abbrev State := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
noncomputable def next (P N : List ℕ) (q w n : ℕ) : State → State := fun (g, r, t, s, a, b) => force n fun n =>
  force (Nat.add b n) fun b => force (Nat.add a (gap P N n g t)) fun a => force (mul g r) fun g =>
  force (mul r q) fun r => force (mul t s) fun t => force (mul s w) fun s => (g, r, t, s, a, b)
/-- The fold of `f` over `digits`, one half after the other. -/
noncomputable def halves (B c : ℕ) (f : ℕ → State → State) (d : ℕ) : ℕ → State → State :=
  Nat.rec (fun n => f (Nat.shiftRight (Nat.mod n (Nat.shiftLeft 1 B)) c))
    (fun d k n x => Prod.rec (fun g y => k (Nat.shiftRight n (Nat.shiftLeft B d)) (g, y))
      (k (Nat.mod n (Nat.shiftLeft 1 (Nat.shiftLeft B d))) x)) d
theorem foldl_digits (B c : ℕ) (f : ℕ → State → State) (d : ℕ) : ∀ n l x,
    (digits B c d n l).foldl (fun x n => f n x) x = l.foldl (fun x n => f n x) (halves B c f d n x) := by
  induction d with
  | zero => intro n l x; rfl
  | succ d ih =>
    intro n l x
    show (digits B c d (n % 1 <<< (B <<< d)) (digits B c d (n >>> (B <<< d)) l)).foldl _ x = _
    rw [ih, ih]; rfl
theorem foldl_next (P N : List ℕ) (q w : ℕ) (l : List ℕ) : ∀ g r t s a b,
    (l.foldl (fun x n => next P N q w n x) (g, r, t, s, a, b)).2.2.2.2 = (loop P N q w l g r t s a, tot l b) := by
  induction l with
  | nil => intros; rfl
  | cons n l ih =>
    intros
    rw [List.foldl_cons, loop_cons, tot_eq, List.sum_cons, ← add_assoc, ← tot_eq, ← ih]
    simp only [next, force_eq]; rfl
/-- `sums` over the digits of `m`, in one fold. -/
noncomputable def folded (n B c q1 q w1 w : ℕ) (P N : List ℕ) (d m top : ℕ) : Bool :=
  Prod.rec (fun a b => Nat.ble a top &&
      Nat.ble (591361 ^ n + ((digits B c d m []).headD 0 + 1) * 2 ^ c) ((2 * b + 2 ^ 60) * 2 ^ c))
    (halves B c (next P N q w) d m (2 ^ 128, q1, 2 ^ 128, w1, 0, 0)).2.2.2.2
theorem sums_digits (n B c q1 q w1 w : ℕ) (P N : List ℕ) (d m top : ℕ) :
    sums n c q1 q w1 w P N (digits B c d m []) top = folded n B c q1 q w1 w P N d m top := by
  rw [folded, ← List.foldl_nil (f := fun x n => next P N q w n x) (b := halves ..), ← foldl_digits, foldl_next, sums]
theorem sums_table (n B c q1 q w1 w : ℕ) (P N : List ℕ) (top : ℕ) : sums n c q1 q w1 w P N (table n B c) top =
    folded n B c q1 q w1 w P N 14 (Nat.mod (Nat.shiftRight (gen B ^ n) (B * (339 * n))) (Nat.shiftLeft 1 (B * 2 ^ 14))) top := by
  rw [table, tableOf, sums_digits]

theorem table_eq {n B : ℕ} (c : ℕ) (h : 591361 ^ n < 2 ^ B) :
    table n B c = (List.range' 0 (2 ^ 14)).map fun i : ℕ => count n i / 2 ^ c := by
  rw [table, tableOf, digits_eq, List.append_nil]
  refine List.map_congr_left fun i hi => ?_
  show digit B ((gen B ^ n) >>> (B * (339 * n)) % 1 <<< (B * 2 ^ 14)) i / _ = _
  rw [Nat.one_shiftLeft, digit_mod _ _ (by simpa using hi), Nat.shiftRight_eq_div_pow, digit_div, count_eq B n i h]
theorem floor_fits (m c : ℕ) : Fits (m / 2 ^ c) 1 (m / 2 ^ c / 2 ^ 128) := by
  have p : (0 : ℝ) < 2 ^ c := by positivity
  rw [Fits, div_mul_cancel₀ _ (by positivity), le_div_iff₀ p, div_le_iff₀ p]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self _ _,
    by exact_mod_cast (Nat.lt_div_mul_add (a := m) (b := 2 ^ c) (by positivity)).le.trans_eq (by ring)⟩
theorem far {α : ℝ} (h : 264 / 10 ^ 9 ≤ α) (m : ℕ) : ∑ i ∈ Ico (2 ^ 14) m, exp (-(α * (i : ℝ) ^ 2)) ≤ 1 / 10 ^ 27 := by
  have r1 : exp (-(α * 2 ^ 14)) ≤ 1 - 1 / 250 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ (add_one_le_exp _)
    norm_num at h ⊢; linarith
  have r2 : exp (-(α * 2 ^ 14)) ^ 2 ^ 14 ≤ 1 / 10 ^ 30 := by
    rw [← exp_nat_mul]
    refine (exp_le_exp.2 (show _ ≤ -((70 : ℕ) * 1 : ℝ) by push_cast; linarith)).trans ?_
    rw [exp_neg, exp_nat_mul, one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (10 : ℝ) ^ 30 ≤ 2.7 ^ 70).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 70))
  calc _ ≤ ∑ i ∈ Ico (2 ^ 14) m, exp (-(α * 2 ^ 14)) ^ i := sum_le_sum fun i hi => by
        have : (2 : ℝ) ^ 14 ≤ i := by exact_mod_cast (mem_Ico.1 hi).1
        rw [← exp_nat_mul]
        exact exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ α) (sub_nonneg.2 this)) i.cast_nonneg])
    _ ≤ _ := geom_sum_Ico_le_of_lt_one (exp_pos _).le (r1.trans_lt (by norm_num))
    _ ≤ (1 / 10 ^ 30) / (1 / 250) := div_le_div₀ (by norm_num) r2 (by norm_num) (le_sub_comm.1 r1)
    _ ≤ _ := by norm_num
end Graupel.Proof.Head.Count
