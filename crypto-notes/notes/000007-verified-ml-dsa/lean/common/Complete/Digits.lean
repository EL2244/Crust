/-! The number of lists of digits with a given value modulo Q at a root r. The counts are the digits of one large number in base 2^w. -/
namespace MlDsa.Complete.Digits

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + f n
/-- The number of lists of j digits below n whose value at r is y modulo Q. -/
def count (Q n r : Nat) : Nat → Nat → Nat
  | 0, y => if y = 0 then 1 else 0
  | j + 1, y => total (fun e => count Q n r j ((y + Q - e * (r ^ j % Q) % Q) % Q)) n

def dig (w N i : Nat) : Nat := N / 2 ^ (w * i) % 2 ^ w
def spread (w Q a N : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => spread w Q a N e + N <<< (w * (e * a % Q))
def fold (w Q full N : Nat) : Nat := (N &&& full) + N >>> (w * Q)
/-- No digit is above M: after a shift, no digit has its top bit. -/
def low (w ones N M : Nat) : Bool := (N + (2 ^ (w - 1) - 1 - M) * ones) &&& (ones <<< (w - 1)) == 0
/-- N holds the counts, M bounds them, and the list holds the bounds for the next steps. -/
def run (w Q n r full ones : Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | M' :: l, a, N, M => let N' := fold w Q full (spread w Q a N n)
    n * M + (2 ^ (w - 1) - 1 - M') < 2 ^ w && (n * M ≤ M' || low w ones N' M') && run w Q n r full ones l (a * r % Q) N' M'
def check (w Q n r : Nat) (l : List Nat) : Bool := let full := 1 <<< (w * Q) - 1; run w Q n r full (full / (2 ^ w - 1)) l (1 % Q) 1 1

variable {w Q n r : Nat}
theorem total_congr {f g : Nat → Nat} (h : ∀ e, f e = g e) (n : Nat) : total f n = total g n := by rw [funext h]
theorem total_add (f g : Nat → Nat) : ∀ n, total f n + total g n = total (fun e => f e + g e) n
  | 0 => rfl
  | n + 1 => by rw [total, total, total, ← total_add f g n]; omega
theorem total_le {f : Nat → Nat} {M : Nat} (h : ∀ e, f e ≤ M) : ∀ n, total f n ≤ n * M
  | 0 => Nat.zero_le _
  | n + 1 => by have := total_le h n; have := h n; rw [total, Nat.succ_mul]; omega
theorem dig_bit (N i b : Nat) : (dig w N i).testBit b = (decide (b < w) && N.testBit (b + w * i)) := by
  rw [dig, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
theorem dig_zero (N : Nat) : dig w N 0 = N % 2 ^ w := by simp [dig]
theorem dig_succ (N i : Nat) : dig w N (i + 1) = dig w (N / 2 ^ w) i := by
  rw [dig, dig, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm w]
theorem dig_add {a b : Nat} (h : ∀ j, dig w a j + dig w b j < 2 ^ w) (i : Nat) : dig w (a + b) i = dig w a i + dig w b i := by
  induction i generalizing a b with
  | zero => have := h 0; rw [dig_zero, dig_zero] at this; rw [dig_zero, dig_zero, dig_zero, Nat.add_mod, Nat.mod_eq_of_lt this]
  | succ i ih =>
    have := h 0
    rw [dig_zero, dig_zero] at this
    rw [dig_succ, dig_succ, dig_succ, Nat.add_div (Nat.two_pow_pos w), if_neg (by omega), Nat.add_zero]
    exact ih fun j => by rw [← dig_succ, ← dig_succ]; exact h _
theorem dig_left (N t i : Nat) : dig w (N <<< (w * t)) i = if t ≤ i then dig w N (i - t) else 0 := Nat.eq_of_testBit_eq fun b => by
  rw [dig_bit, Nat.testBit_shiftLeft]
  split
  · next c =>
    have := Nat.mul_le_mul_left w c
    rw [dig_bit, Nat.mul_sub, decide_eq_true (show b + w * i ≥ w * t by omega), Bool.true_and, show b + w * i - w * t = b + (w * i - w * t) by omega]
  · next c =>
    have := Nat.mul_le_mul_left w (show i + 1 ≤ t by omega)
    rw [Nat.mul_succ] at this
    by_cases h : b < w
    · rw [decide_eq_false (show ¬ b + w * i ≥ w * t by omega)]; simp
    · simp [h]
theorem dig_right (N t i : Nat) : dig w (N >>> (w * t)) i = dig w N (i + t) := Nat.eq_of_testBit_eq fun b => by
  rw [dig_bit, dig_bit, Nat.testBit_shiftRight, Nat.mul_add]; congr 2; omega
theorem dig_and (a b i : Nat) : dig w (a &&& b) i = dig w a i &&& dig w b i := Nat.eq_of_testBit_eq fun k => by
  rw [Nat.testBit_and, dig_bit, dig_bit, dig_bit, Nat.testBit_and]; cases decide (k < w) <;> simp
theorem dig_cut (N i : Nat) : dig w (N &&& (1 <<< (w * Q) - 1)) i = if i < Q then dig w N i else 0 := Nat.eq_of_testBit_eq fun b => by
  rw [dig_bit, Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  split
  · next c =>
    have := Nat.mul_le_mul_left w (show i + 1 ≤ Q by omega)
    rw [Nat.mul_succ] at this
    rw [dig_bit]
    by_cases h : b < w
    · rw [decide_eq_true (show b + w * i < w * Q by omega), Bool.and_true]
    · simp [h]
  · next c =>
    have := Nat.mul_le_mul_left w (show Q ≤ i by omega)
    rw [decide_eq_false (show ¬ b + w * i < w * Q by omega)]; simp
def units (w : Nat) : Nat → Nat
  | 0 => 0
  | Q + 1 => units w Q * 2 ^ w + 1
theorem units_mul (Q : Nat) : units w Q * (2 ^ w - 1) + 1 = 2 ^ (w * Q) := by
  obtain ⟨b, e⟩ : ∃ b, 2 ^ w = b + 1 := ⟨2 ^ w - 1, by have := Nat.two_pow_pos w; omega⟩
  induction Q with
  | zero => simp [units]
  | succ Q ih => rw [units, Nat.mul_succ, Nat.pow_add, ← ih, e, Nat.add_sub_cancel]; grind
theorem units_eq (hw : 0 < w) : (1 <<< (w * Q) - 1) / (2 ^ w - 1) = units w Q := by
  have := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  rw [Nat.one_shiftLeft, ← units_mul, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
theorem dig_units {K : Nat} (h : K < 2 ^ w) (Q i : Nat) : dig w (K * units w Q) i = if i < Q then K else 0 := by
  induction Q generalizing i with
  | zero => simp [units, dig]
  | succ Q ih =>
    rw [units, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_comm]
    cases i with
    | zero => rw [dig_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h, if_pos (Nat.succ_pos Q)]
    | succ i =>
      rw [dig_succ, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h, Nat.zero_add, ih]
      simp only [Nat.add_lt_add_iff_right]
theorem low_le (hw : 0 < w) {N M b : Nat} (h : ∀ j, dig w N j ≤ b) (hb : b + (2 ^ (w - 1) - 1 - M) < 2 ^ w)
    (c : low w (units w Q) N M = true) {i : Nat} (hi : i < Q) : dig w N i ≤ M := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hb
  have p := Nat.two_pow_pos v
  have s : 2 ^ (v + 1) = 2 ^ v * 2 := Nat.pow_succ ..
  have k := fun j => dig_units (w := v + 1) (K := 2 ^ v - 1 - M) (by omega) Q j
  have z := congrArg (fun x => (dig (v + 1) x i).testBit v) (eq_of_beq c)
  simp only [Nat.add_sub_cancel] at z
  rw [dig_and, Nat.shiftLeft_eq, Nat.mul_comm (units ..), dig_units (by omega), dig_add fun j => by have := h j; rw [k]; split <;> omega,
    k, if_pos hi, if_pos hi, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, dig_bit 0, Nat.zero_testBit, Bool.and_false] at z
  have := h i
  refine Nat.le_of_not_lt fun g => ?_
  rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)] at z
  cases z
theorem dig_spread {N M a : Nat} (h : ∀ j, dig w N j ≤ M) (n : Nat) (hn : n * M < 2 ^ w) (i : Nat) :
    dig w (spread w Q a N n) i = total (fun e => if e * a % Q ≤ i then dig w N (i - e * a % Q) else 0) n := by
  have b : ∀ i e, (if e * a % Q ≤ i then dig w N (i - e * a % Q) else 0) ≤ M := fun i e => by split; exact h _; exact Nat.zero_le _
  induction n generalizing i with
  | zero => simp [spread, total, dig]
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    rw [spread, dig_add fun j => by
      have := total_le (b j) n; have := b j n; rw [ih (by omega), dig_left]; omega, ih (by omega), dig_left, total]
/-- The digits of N are the values of c below Q. -/
def Holds (w Q N : Nat) (c : Nat → Nat) : Prop := ∀ i, dig w N i = if i < Q then c i else 0
theorem holds_next (hQ : 0 < Q) {N M a : Nat} {c : Nat → Nat} (h : Holds w Q N c) (hM : ∀ j, dig w N j ≤ M) (hn : n * M < 2 ^ w) :
    let N' := fold w Q (1 <<< (w * Q) - 1) (spread w Q a N n)
    Holds w Q N' (fun y => total (fun e => c ((y + Q - e * a % Q) % Q)) n) ∧ ∀ j, dig w N' j ≤ n * M := by
  have s : ∀ j, dig w (spread w Q a N n &&& (1 <<< (w * Q) - 1)) j + dig w (spread w Q a N n >>> (w * Q)) j =
      if j < Q then total (fun e => dig w N ((j + Q - e * a % Q) % Q)) n else 0 := fun j => by
    rw [dig_cut, dig_right, dig_spread hM n hn, dig_spread hM n hn]
    split
    · rw [total_add]
      refine total_congr (fun e => ?_) n
      have := Nat.mod_lt (e * a) hQ
      generalize e * a % Q = t at this ⊢
      rw [if_pos (show t ≤ j + Q by omega)]
      split
      · rw [h (j + Q - t), if_neg (by omega), show j + Q - t = j - t + Q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; rfl
      · rw [Nat.mod_eq_of_lt (by omega), Nat.zero_add]
    · have := total_le (f := fun e => if e * a % Q ≤ j + Q then dig w N (j + Q - e * a % Q) else 0) (M := 0) (fun e => by
        have := Nat.mod_lt (e * a) hQ
        rw [h, if_neg (show ¬ j + Q - e * a % Q < Q by omega)]; simp) n
      omega
  have b : ∀ j, (if j < Q then total (fun e => dig w N ((j + Q - e * a % Q) % Q)) n else 0) ≤ n * M := fun j => by
    split; exact total_le (fun _ => hM _) n; exact Nat.zero_le _
  have d := dig_add fun j => (s j).symm ▸ Nat.lt_of_le_of_lt (b j) hn
  refine ⟨fun i => ?_, fun j => by rw [fold, d, s]; exact b j⟩
  rw [fold, d, s]
  exact congrArg (ite _ · _) (total_congr (fun e => by rw [h, if_pos (Nat.mod_lt _ hQ)]) n)
theorem run_le (hw : 0 < w) (hQ : 0 < Q) (l : List Nat) {j N M : Nat} (h : Holds w Q N (count Q n r j)) (hM : ∀ i, dig w N i ≤ M)
    (c : run w Q n r (1 <<< (w * Q) - 1) (units w Q) l (r ^ j % Q) N M = true) {y : Nat} (hy : y < Q) :
    count Q n r (j + l.length) y ≤ l.getLastD M := by
  induction l generalizing j N M with
  | nil => have := hM y; rwa [h, if_pos hy] at this
  | cons M' l ih =>
    simp only [run, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
    obtain ⟨a, b⟩ := holds_next (a := r ^ j % Q) hQ h hM (n := n) (by omega)
    rw [List.length_cons, List.getLastD_cons, show j + (l.length + 1) = j + 1 + l.length by omega]
    refine ih a (fun i => c.1.2.elim (Nat.le_trans (b i)) fun z => ?_) (by rw [Nat.pow_succ, ← Nat.mod_mul_mod]; exact c.2)
    by_cases hi : i < Q
    · exact low_le hw b c.1.1 z hi
    · rw [a, if_neg hi]; exact Nat.zero_le _
theorem count_le (hw : 0 < w) (hQ : 0 < Q) {l : List Nat} (c : check w Q n r l = true) {y : Nat} (hy : y < Q) :
    count Q n r l.length y ≤ l.getLastD 1 := by
  have one : ∀ i, dig w 1 i = if i = 0 then 1 else 0 := fun i => by
    have := dig_units (Nat.one_lt_two_pow (Nat.ne_of_gt hw)) 1 i
    simpa [units] using this
  have := run_le (n := n) (r := r) hw hQ l (j := 0) (N := 1) (M := 1) (fun i => by rw [one, count]; split <;> split <;> omega)
    (fun i => by rw [one]; split <;> omega) (by rw [← units_eq hw]; exact c) hy
  rwa [Nat.zero_add] at this

/-- A root of order 32. -/
def root : Nat := 7778734
end MlDsa.Complete.Digits
