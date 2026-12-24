import Aggregate.Honest.Proof.Packed.Defs
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-! # Lanes of packed numbers -/

namespace Aggregate.Honest.Packed
variable {β : Type} {c x y : ℕ} {f g : ℕ → ℕ}

theorem now_eq (n : ℕ) (z : β) (k : ℕ → β) : now n z k = k n := (rfl)
theorem keep_eq (z : β) (f : ℕ → ℕ) : ∀ n i (k : List ℕ → β), keep z f n i k = k ((List.range' i n).map f)
  | 0, _, _ => rfl
  | n + 1, i, k => keep_eq z f n (i + 1) fun l => k (f i :: l)
theorem each_eq {α : Type} (z : β) (f : α → ℕ) : ∀ (l : List α) (k : List ℕ → β), each z f l k = k (l.map f)
  | [], _ => rfl
  | a :: l, k => each_eq z f l fun r => k (f a :: r)
theorem both_eq {f : ℕ → ℕ → ℕ} : ∀ {l l' : List ℕ} {k : List ℕ → Bool}, both false f l l' k = true →
    l.length ≤ l'.length ∧ k (List.zipWith f l l') = true
  | [], _, _, h => ⟨Nat.zero_le _, h⟩
  | a :: l, b :: l', k, h => by
    obtain ⟨h1, h2⟩ := both_eq (l := l) (l' := l') (k := fun r => k (f a b :: r)) h
    exact ⟨Nat.succ_le_succ h1, h2⟩

theorem dig_eq (c x i : ℕ) : dig c x i = x / 2 ^ (c * i) % 2 ^ c := congrArg (· % 2 ^ c) (Nat.shiftRight_eq_div_pow x _)
theorem dig_lt (c x i : ℕ) : dig c x i < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos c)
theorem dig_zero (c x : ℕ) : dig c x 0 = x % 2 ^ c := by simp [dig_eq]
theorem dig_succ (c x i : ℕ) : dig c x (i + 1) = dig c (x / 2 ^ c) i := by
  rw [dig_eq, dig_eq, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, add_comm]
theorem bit_dig (c x i z : ℕ) : (dig c x i).testBit z = (decide (z < c) && x.testBit (c * i + z)) := by
  rw [dig_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]

/-- Lane i of width c of the number x holds f i. -/
def Has (c x : ℕ) (f : ℕ → ℕ) : Prop := ∀ i, dig c x i = f i

theorem Has.cast (h : Has c x f) (e : ∀ i, f i = g i) : Has c x g := fun i => (h i).trans (e i)
theorem Has.self (c x : ℕ) : Has c x (dig c x) := fun _ => rfl
theorem Has.zero : Has c 0 fun _ => 0 := fun i => by simp [dig_eq]
theorem dig_add : ∀ (i : ℕ) {x y : ℕ}, (∀ j, dig c x j + dig c y j < 2 ^ c) → dig c (x + y) i = dig c x i + dig c y i
  | 0, x, y, h => by
    have := h 0
    rw [dig_zero, dig_zero] at this
    rw [dig_zero, dig_zero, dig_zero, Nat.add_mod, Nat.mod_eq_of_lt this]
  | i + 1, x, y, h => by
    have := h 0
    rw [dig_zero, dig_zero] at this
    rw [dig_succ, dig_succ, dig_succ, Nat.add_div (by positivity), if_neg (by omega), add_zero]
    exact dig_add i fun j => by simpa only [dig_succ] using h (j + 1)
theorem Has.add (hx : Has c x f) (hy : Has c y g) (h : ∀ i, f i + g i < 2 ^ c) : Has c (x + y) fun i => f i + g i := fun i => by
  rw [dig_add i fun j => by rw [hx, hy]; exact h j, hx, hy]
theorem dig_mul (a : ℕ) : ∀ (i : ℕ) {x : ℕ}, (∀ j, a * dig c x j < 2 ^ c) → dig c (a * x) i = a * dig c x i
  | 0, x, h => by
    have := h 0
    rw [dig_zero] at this
    rw [dig_zero, dig_zero, ← Nat.mul_mod_mod, Nat.mod_eq_of_lt this]
  | i + 1, x, h => by
    have := h 0
    rw [dig_zero] at this
    have e : a * x = a * (x % 2 ^ c) + 2 ^ c * (a * (x / 2 ^ c)) := by
      conv_lhs => rw [← Nat.mod_add_div x (2 ^ c)]
      ring
    rw [dig_succ, dig_succ, e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]
    exact dig_mul a i fun j => by simpa only [dig_succ] using h (j + 1)
theorem Has.mul (hx : Has c x f) (a : ℕ) (h : ∀ i, a * f i < 2 ^ c) : Has c (a * x) fun i => a * f i := fun i => by
  rw [dig_mul a i fun j => by rw [hx]; exact h j, hx]
theorem le_of_digs (hc : 0 < c) : ∀ (y x : ℕ), (∀ j, dig c y j ≤ dig c x j) → y ≤ x := fun y => by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x h
    rcases Nat.eq_zero_or_pos y with rfl | p
    · exact Nat.zero_le _
    have a := ih _ (Nat.div_lt_self p (Nat.one_lt_two_pow hc.ne')) (x / 2 ^ c) fun j => by simpa only [dig_succ] using h (j + 1)
    have b := h 0
    rw [dig_zero, dig_zero] at b
    rw [← Nat.mod_add_div y (2 ^ c), ← Nat.mod_add_div x (2 ^ c)]
    exact Nat.add_le_add b (Nat.mul_le_mul_left _ a)
theorem dig_sub (hc : 0 < c) : ∀ (i : ℕ) {x y : ℕ}, (∀ j, dig c y j ≤ dig c x j) → dig c (x - y) i = dig c x i - dig c y i := by
  have key : ∀ x y, (∀ j, dig c y j ≤ dig c x j) →
      x - y = x % 2 ^ c - y % 2 ^ c + 2 ^ c * (x / 2 ^ c - y / 2 ^ c) ∧ x % 2 ^ c - y % 2 ^ c < 2 ^ c := fun x y h => by
    have a := Nat.mul_le_mul_left (2 ^ c) (le_of_digs hc (y / 2 ^ c) (x / 2 ^ c) fun j => by simpa only [dig_succ] using h (j + 1))
    have b := h 0
    rw [dig_zero, dig_zero] at b
    have := Nat.mod_add_div x (2 ^ c)
    have := Nat.mod_add_div y (2 ^ c)
    have := Nat.mod_lt x (show 0 < 2 ^ c by positivity)
    rw [Nat.mul_sub]
    omega
  intro i
  induction i with
  | zero => exact fun {x y} h => by rw [dig_zero, dig_zero, dig_zero, (key x y h).1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (key x y h).2]
  | succ i ih =>
    intro x y h
    rw [dig_succ, dig_succ, dig_succ, (key x y h).1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (key x y h).2, zero_add]
    exact ih fun j => by simpa only [dig_succ] using h (j + 1)
theorem Has.sub (hc : 0 < c) (hx : Has c x f) (hy : Has c y g) (h : ∀ i, g i ≤ f i) : Has c (x - y) fun i => f i - g i := fun i => by
  rw [dig_sub hc i fun j => by rw [hx, hy]; exact h j, hx, hy]

theorem dig_and (c x y i : ℕ) : dig c (x &&& y) i = dig c x i &&& dig c y i :=
  Nat.eq_of_testBit_eq fun z => by simp only [bit_dig, Nat.testBit_and]; cases decide (z < c) <;> simp
theorem dig_or (c x y i : ℕ) : dig c (x ||| y) i = dig c x i ||| dig c y i :=
  Nat.eq_of_testBit_eq fun z => by simp only [bit_dig, Nat.testBit_or]; cases decide (z < c) <;> simp
theorem dig_right (c x s i : ℕ) : dig c (x >>> (c * s)) i = dig c x (i + s) :=
  Nat.eq_of_testBit_eq fun z => by simp only [bit_dig, Nat.testBit_shiftRight]; congr 2; ring
theorem dig_left (c x s i : ℕ) : dig c (x <<< (c * s)) i = if i < s then 0 else dig c x (i - s) :=
  Nat.eq_of_testBit_eq fun z => by
    rw [bit_dig, Nat.testBit_shiftLeft]
    split_ifs with h
    · have : c * (i + 1) ≤ c * s := Nat.mul_le_mul_left _ h
      by_cases hz : z < c
      · simp [show ¬ c * s ≤ c * i + z by rw [Nat.mul_succ] at this; omega]
      · simp [hz]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [bit_dig, Nat.add_sub_cancel_left, Nat.mul_add, add_assoc, Nat.add_sub_cancel_left]
      simp
theorem dig_cons {v : ℕ} (hv : v < 2 ^ c) (x i : ℕ) : dig c (v + x <<< c) i = if i = 0 then v else dig c x (i - 1) := by
  rw [Nat.shiftLeft_eq, mul_comm]
  cases i
  · rw [dig_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, if_pos rfl]
  · rw [dig_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hv, zero_add]; rfl
theorem has_rep {v : ℕ} (hv : v < 2 ^ c) : ∀ n, Has c (rep c v n) fun i => if i < n then v else 0
  | 0 => Has.zero
  | n + 1 => fun i => by
    rw [show rep c v (n + 1) = v + rep c v n <<< c from rfl, dig_cons hv, has_rep hv n]
    cases i <;> simp
theorem has_one {v : ℕ} (hv : v < 2 ^ c) (s : ℕ) : Has c (v <<< (c * s)) fun i => if i = s then v else 0 := fun i => by
  rw [dig_left]
  dsimp only
  split_ifs with a b b
  · omega
  · rfl
  · rw [b, Nat.sub_self, dig_zero, Nat.mod_eq_of_lt hv]
  · obtain ⟨j, e⟩ : ∃ j, i - s = j + 1 := ⟨i - s - 1, by omega⟩
    rw [e, dig_succ, Nat.div_eq_of_lt hv]; simp [dig_eq]

theorem sumK_eq (f : ℕ → ℕ) : ∀ n i, sumK f n i = ∑ j ∈ Finset.range n, f (i + j)
  | 0, _ => rfl
  | n + 1, i => by
    rw [show sumK f (n + 1) i = f i + sumK f n (i + 1) from rfl, sumK_eq f n, Finset.sum_range_succ', add_comm]
    simp [add_assoc, add_comm 1]
/-- A sum of numbers, lane by lane. -/
theorem has_sum {F : ℕ → ℕ} {G : ℕ → ℕ → ℕ} : ∀ n, (∀ j < n, Has c (F j) (G j)) → (∀ i, ∑ j ∈ Finset.range n, G j i < 2 ^ c) →
    Has c (∑ j ∈ Finset.range n, F j) fun i => ∑ j ∈ Finset.range n, G j i
  | 0, _, _ => Has.zero
  | n + 1, h, b => by
    simp only [Finset.sum_range_succ] at b ⊢
    exact (has_sum n (fun j hj => h j (by omega)) fun i => by have := b i; omega).add (h n (by omega)) b

end Aggregate.Honest.Packed
