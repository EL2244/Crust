/-! Sums over the subsets of `[n]`, written as numbers below `2 ^ n`: inclusion and exclusion, and rotations. -/
namespace Selection.Count

def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum n f + f n

variable {n : Nat} {f g : Nat → Int}

theorem sum_congr (h : ∀ k < n, f k = g k) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih fun k hk => h k (by omega), h n (by omega)]

theorem sum_add (n) (f g : Nat → Int) : sum n (fun k => f k + g k) = sum n f + sum n g := by
  induction n <;> simp only [sum, *] <;> omega

theorem sum_mul (n) (c : Int) (f : Nat → Int) : sum n (fun k => c * f k) = c * sum n f := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_const (n) (c : Int) : sum n (fun _ => c) = n * c := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_comm (n m) (f : Nat → Nat → Int) : sum n (fun i => sum m (f i)) = sum m fun j => sum n (f · j) := by
  induction n with
  | zero => simp only [sum, sum_const]; omega
  | succ n ih => simp only [sum, ih, sum_add]

theorem sum_le (h : ∀ k < n, f k ≤ g k) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => have := ih fun k hk => h k (by omega); have := h n (by omega); simp only [sum]; omega

theorem le_sum (h : ∀ k, 0 ≤ f k) {k} (hk : k < n) : f k ≤ sum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := sum_le (n := n) fun k _ => h k
    have := h n
    rw [sum_const] at *
    rw [sum]
    by_cases e : k = n
    · subst e; omega
    · have := ih (by omega); omega

theorem sum_dvd {m : Int} (h : ∀ k < n, m ∣ f k - g k) : m ∣ sum n f - sum n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have := Int.dvd_add (ih fun k hk => h k (by omega)) (h n (by omega))
    rwa [show sum n f - sum n g + (f n - g n) = sum (n + 1) f - sum (n + 1) g by simp only [sum]; omega] at this

theorem sum_split (n m) (f : Nat → Int) : sum (n + m) f = sum n f + sum m fun k => f (n + k) := by
  induction m with
  | zero => simp [sum]
  | succ m ih => rw [← Nat.add_assoc, sum, ih, sum]; omega

theorem sum_first (n) (f : Nat → Int) : sum (n + 1) f = f 0 + sum n fun k => f (k + 1) := by
  rw [Nat.add_comm, sum_split]; simp [sum, Nat.add_comm]

theorem sum_stride (m n) (f : Nat → Int) : sum (m * n) f = sum m fun i => sum n fun q => f (i + m * q) := by
  induction n with
  | zero => simp [sum, sum_const]
  | succ n ih => rw [Nat.mul_succ, sum_split, ih]; simp only [sum, sum_add, Nat.add_comm (m * n)]

theorem sum_two (n) (f : Nat → Int) : sum (2 * n) f = sum n (fun q => f (2 * q)) + sum n fun q => f (2 * q + 1) := by
  simp [sum_stride, sum, Nat.add_comm]

theorem sum_reverse (n) (f : Nat → Int) : sum n (fun k => f (n - k)) = sum n fun k => f (k + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_first, sum, ← ih]; simp only [Nat.add_sub_add_right, Nat.sub_zero]; omega

theorem sum_turn (h : ∀ k, f (k + n) = f k) (c) : sum n (fun k => f (k + c)) = sum n f := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have h1 := sum_first n fun k => f (k + c)
    have h2 := h c
    rw [sum, ih, Nat.add_comm n, Nat.zero_add] at h1
    rw [sum_congr (g := fun k => f (k + 1 + c)) fun k _ => by congr 1; omega]
    omega

/-! Inclusion and exclusion -/

def ones : (n A : Nat) → Nat
  | 0, _ => 0
  | n + 1, A => A % 2 + ones n (A / 2)

def sign (n A : Nat) : Int := if (n + ones n A) % 2 = 1 then -1 else 1

open Classical in
theorem sieve (n) (r : Nat → Prop) : sum (2 ^ n) (fun A => sign n A * if ∀ e < n, r e → A.testBit e then 1 else 0) =
    if ∀ e < n, r e then 1 else 0 := by
  induction n generalizing r with
  | zero => simp [sum, sign, ones]
  | succ n ih =>
    have s0 (q) : sign (n + 1) (2 * q) = -1 * sign n q := by
      simp only [sign, ones, show 2 * q / 2 = q by omega]; split <;> split <;> omega
    have s1 (q) : sign (n + 1) (2 * q + 1) = sign n q := by
      simp only [sign, ones, show (2 * q + 1) / 2 = q by omega]; split <;> split <;> omega
    rw [Nat.pow_succ', sum_two]
    simp only [s0, s1, Nat.forall_lt_succ_left', Nat.testBit_succ, Nat.testBit_zero, Int.mul_assoc, sum_mul,
      show ∀ q, 2 * q / 2 = q by omega, show ∀ q, (2 * q + 1) / 2 = q by omega,
      show ∀ q, (2 * q % 2 = 1) = False by simp, show ∀ q, ((2 * q + 1) % 2 = 1) = True by simp]
    have := ih fun e => r (e + 1)
    by_cases h : r 0 <;> simp [h, sum_const] at this ⊢ <;> omega

/-! Rotations of `n + 1` bits -/

def rot (n A : Nat) : Nat := A / 2 + 2 ^ n * (A % 2)

def rots (n : Nat) : (c A : Nat) → Nat
  | 0, A => A
  | c + 1, A => rots n c (rot n A)

variable {A : Nat}

theorem rot_lt (h : A < 2 ^ (n + 1)) : rot n A < 2 ^ (n + 1) := by
  rw [rot, Nat.pow_succ] at *
  rcases Nat.mod_two_eq_zero_or_one A with e | e <;> rw [e] <;> omega

theorem rots_lt (c) (h : A < 2 ^ (n + 1)) : rots n c A < 2 ^ (n + 1) := by
  induction c generalizing A with
  | zero => exact h
  | succ c ih => exact ih (rot_lt h)

theorem rots_add (c c' A) : rots n (c + c') A = rots n c (rots n c' A) := by
  induction c' generalizing A with
  | zero => rfl
  | succ c' ih => exact ih _

theorem bit_rot (h : A < 2 ^ (n + 1)) {e} (he : e < n + 1) : (rot n A).testBit e = A.testBit ((e + 1) % (n + 1)) := by
  rw [rot, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (by rw [Nat.pow_succ] at h; omega)]
  split
  · rw [Nat.mod_eq_of_lt (by omega), Nat.testBit_succ]
  · rw [show e = n by omega]; simp

theorem bit_rots (c) (h : A < 2 ^ (n + 1)) {e} (he : e < n + 1) :
    (rots n c A).testBit e = A.testBit ((e + c) % (n + 1)) := by
  induction c generalizing A with
  | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt he]; rfl
  | succ c ih => rw [rots, ih (rot_lt h), bit_rot h (Nat.mod_lt _ (by omega)), Nat.mod_add_mod, Nat.add_assoc]

theorem rots_period (c) (h : A < 2 ^ (n + 1)) : rots n (c + (n + 1)) A = rots n c A := by
  rw [rots_add]; congr 1
  refine Nat.eq_of_testBit_eq fun e => ?_
  by_cases he : e < n + 1
  · rw [bit_rots _ h he, Nat.add_mod_right, Nat.mod_eq_of_lt he]
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt he)
    have := rots_lt (n + 1) h
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem rots_mod (c) (h : A < 2 ^ (n + 1)) : rots n (c % (n + 1)) A = rots n c A := by
  induction c using Nat.strongRecOn with
  | _ c ih =>
    by_cases hc : c < n + 1
    · rw [Nat.mod_eq_of_lt hc]
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + (n + 1) := ⟨c - (n + 1), by omega⟩
      rw [Nat.add_mod_right, ih _ (by omega), rots_period _ h]

theorem sum_rot (f : Nat → Int) : sum (2 ^ (n + 1)) (fun A => f (rot n A)) = sum (2 ^ (n + 1)) f := by
  rw [Nat.pow_succ', sum_two, Nat.two_mul (2 ^ n), sum_split]
  simp only [rot, show ∀ q, 2 * q / 2 = q by omega, show ∀ q, (2 * q + 1) / 2 = q by omega,
    show ∀ q, 2 * q % 2 = 0 by omega, show ∀ q, (2 * q + 1) % 2 = 1 by omega, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
    Nat.add_comm (2 ^ n)]

theorem sum_rots (c) (f : Nat → Int) : sum (2 ^ (n + 1)) (fun A => f (rots n c A)) = sum (2 ^ (n + 1)) f := by
  induction c with
  | zero => rfl
  | succ c ih => exact (sum_rot fun A => f (rots n c A)).trans ih

theorem ones_top (n) {q b : Nat} (h : q < 2 ^ n) (hb : b < 2) : ones (n + 1) (q + 2 ^ n * b) = b + ones n q := by
  induction n generalizing q with
  | zero => simp only [ones] at *; omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [ones, ones.eq_2 q, Nat.pow_succ, Nat.mul_right_comm, show (q + 2 ^ n * b * 2) / 2 = q / 2 + 2 ^ n * b by omega,
      ih (by omega)]
    omega

theorem sign_rots (c) (h : A < 2 ^ (n + 1)) : sign (n + 1) (rots n c A) = sign (n + 1) A := by
  induction c generalizing A with
  | zero => rfl
  | succ c ih =>
    rw [rots, ih (rot_lt h), sign, sign, rot, ones_top n (by rw [Nat.pow_succ] at h; omega) (by omega), ones]

/-- `A` is the least of its rotations. -/
def Least (n A : Nat) : Prop := ∀ c < n + 1, A ≤ rots n c A

theorem Least.le (h : A < 2 ^ (n + 1)) (l : Least n A) (c) : A ≤ rots n c A :=
  rots_mod c h ▸ l _ (Nat.mod_lt _ (by omega))

theorem exists_least (n A : Nat) : ∃ c, Least n (rots n c A) := by
  suffices ∀ m c, rots n c A = m → ∃ c, Least n (rots n c A) from this _ 0 rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro c e
    refine Classical.byContradiction fun hn => hn ⟨c, fun c' _ => Nat.le_of_not_lt fun hl => hn ?_⟩
    exact ih _ (e ▸ hl) (c' + c) (rots_add ..)

/-- A sum over all sets is a weighted sum over the rotations of the least ones. -/
theorem sum_orbits (f u : Nat → Int) (h0 : ∀ A < 2 ^ (n + 1), ¬Least n A → u A = 0)
    (h1 : ∀ A < 2 ^ (n + 1), Least n A → u A * sum (n + 1) (fun c => if A = rots n c A then 1 else 0) = (n + 1 : Nat)) :
    (n + 1 : Nat) * sum (2 ^ (n + 1)) f = sum (2 ^ (n + 1)) fun A => u A * sum (n + 1) fun c => f (rots n c A) := by
  have key (A) (h : A < 2 ^ (n + 1)) : sum (n + 1) (fun c => u (rots n c A)) = (n + 1 : Nat) := by
    obtain ⟨c, l⟩ := exists_least n A
    have hB := rots_lt c h
    rw [← sum_turn (f := fun c => u (rots n c A)) (fun k => by rw [rots_period _ h]) c, ← h1 _ hB l, ← sum_mul]
    refine sum_congr fun k hk => ?_
    rw [rots_add]
    split
    · next e => rw [← e, Int.mul_one]
    · next e =>
      rw [Int.mul_zero]
      refine h0 _ (rots_lt _ hB) fun l' => e (Nat.le_antisymm (l k hk) ?_)
      have := l'.le (rots_lt _ hB) (n + 1 - k)
      rwa [← rots_add (n + 1 - k), show n + 1 - k + k = 0 + (n + 1) by omega, rots_period _ hB] at this
  calc _ = sum (2 ^ (n + 1)) fun A => sum (n + 1) fun c => u (rots n c A) * f (rots n (n + 1 - c) (rots n c A)) := by
        rw [← sum_mul]
        refine sum_congr fun A h => ?_
        rw [← key A h, Int.mul_comm, ← sum_mul]
        refine sum_congr fun c hc => ?_
        rw [← rots_add, show n + 1 - c + c = 0 + (n + 1) by omega, rots_period _ h, Int.mul_comm]; rfl
    _ = sum (2 ^ (n + 1)) fun A => sum (n + 1) fun c => u A * f (rots n (n + 1 - c) A) := by
        rw [sum_comm, sum_comm (2 ^ (n + 1))]
        exact sum_congr fun c _ => sum_rots c fun A => u A * f (rots n (n + 1 - c) A)
    _ = _ := sum_congr fun A h => by
        rw [sum_mul, sum_reverse _ fun c => f (rots n c A),
          sum_turn (f := fun c => f (rots n c A)) (fun k => by rw [rots_period _ h]) 1]

end Selection.Count
