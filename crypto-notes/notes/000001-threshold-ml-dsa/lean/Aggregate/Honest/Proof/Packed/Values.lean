import Aggregate.Honest.Proof.Packed.Lanes
import Mathlib.Data.ZMod.Basic

/-! # Arithmetic modulo a prime, in lanes -/

namespace Aggregate.Honest.Packed
open Finset
variable {H : Half} {m t x : ℕ} {f : ℕ → ℕ}

theorem dig_even (x i : ℕ) : dig 128 x i % 2 ^ 64 = dig 64 x (2 * i) := Nat.eq_of_testBit_eq fun z => by
  rw [Nat.testBit_mod_two_pow, bit_dig, bit_dig, show 64 * (2 * i) = 128 * i by ring]
  by_cases h : z < 64 <;> simp [h]; omega
theorem dig_odd (x i : ℕ) : dig 128 (x >>> 64) i % 2 ^ 64 = dig 64 x (2 * i + 1) := Nat.eq_of_testBit_eq fun z => by
  rw [Nat.testBit_mod_two_pow, bit_dig, bit_dig, Nat.testBit_shiftRight, show 64 * (2 * i + 1) + z = 64 + (128 * i + z) by ring]
  by_cases h : z < 64 <;> simp [h]; omega
theorem dig_high (x i : ℕ) : dig 128 x i / 2 ^ 64 = dig 64 x (2 * i + 1) := Nat.eq_of_testBit_eq fun z => by
  rw [Nat.testBit_div_two_pow, bit_dig, bit_dig, show 64 * (2 * i + 1) + z = 128 * i + (z + 64) by ring]
  by_cases h : z < 64 <;> simp [h, show (z + 64 < 128) = (z < 64) by simp; omega]
theorem dig_top (x i : ℕ) : dig 128 (x >>> 77) i % 2 ^ 51 = dig 128 x i / 2 ^ 77 := Nat.eq_of_testBit_eq fun z => by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, bit_dig, bit_dig, Nat.testBit_shiftRight,
    show 128 * i + (z + 77) = 77 + (128 * i + z) by ring]
  by_cases h : z < 51 <;> simp [h, show (z + 77 < 128) = (z < 51) by simp; omega]; omega

/-- The prime is below 2^23, and its factor divides numbers below 2^53. -/
def Half.Sized (H : Half) : Prop := 1 < H.q ∧ H.q < 2 ^ 23 ∧ 2 ^ 77 ≤ H.inv * H.q ∧ H.inv * H.q < 2 ^ 77 + 2 ^ 24 ∧ H.inv < 2 ^ 56
instance : Decidable H.Sized := by unfold Half.Sized; infer_instance

theorem quotient (h : H.Sized) {a : ℕ} (ha : a < 2 ^ 53) : H.inv * a / 2 ^ 77 = a / H.q := by
  obtain ⟨h1, -, h3, h4, -⟩ := h
  have e := Nat.div_add_mod a H.q
  have r := Nat.mod_lt a (show 0 < H.q by omega)
  generalize a / H.q = d at *
  generalize a % H.q = c at *
  refine Nat.div_eq_of_lt_le ?_ ?_
  · nlinarith
  · have : H.inv * H.q * a < (d + 1) * 2 ^ 77 * H.q := by
      calc H.inv * H.q * a ≤ (2 ^ 77 + 2 ^ 24) * a := Nat.mul_le_mul_right _ h4.le
        _ < 2 ^ 77 * (a + 1) := by omega
        _ ≤ 2 ^ 77 * (H.q * (d + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right (a := H.q) (by nlinarith)

theorem cut_has (h : H.Sized) (ht : Has 128 t fun i => if i < 256 then 2251799813685247 else 0) (hx : Has 128 x f)
    (b : ∀ i, f i < 2 ^ 53) (z : ∀ i, 256 ≤ i → f i = 0) : Has 128 (cut H t x) fun i => f i % H.q := by
  have a := hx.mul H.inv fun i => by have := Nat.mul_lt_mul'' h.2.2.2.2 (b i); omega
  have c : Has 128 ((H.inv * x) >>> 77 &&& t) fun i => f i / H.q := fun i => by
    rw [dig_and, ht]
    dsimp only
    split_ifs with c
    · rw [show 2251799813685247 = 2 ^ 51 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, dig_top, a, quotient h (b i)]
    · simp [z i (by omega)]
  refine (hx.sub (by norm_num) (c.mul H.q fun i => ?_) fun i => Nat.mul_div_le _ _).cast fun i => (Nat.mod_def _ _).symm
  have := Nat.mul_div_le (f i) H.q
  have := b i
  omega

theorem reduce_has (h : H.Sized) (hm : Has 128 m fun i => if i < 256 then 18446744073709551615 else 0)
    (ht : Has 128 t fun i => if i < 256 then 2251799813685247 else 0) (hx : Has 64 x f) (b : ∀ i, f i < 2 ^ 53) (z : ∀ i, 512 ≤ i → f i = 0)
    {s : ℕ} (hs : s ≤ 64) : Has 128 (reduce H m t s x) fun i => f (2 * i) % H.q + 2 ^ s * (f (2 * i + 1) % H.q) := by
  have part : ∀ y (g : ℕ → ℕ), (∀ i, dig 128 y i % 2 ^ 64 = f (g i)) → (∀ i, 2 * i ≤ g i) →
      Has 128 (cut H t (y &&& m)) fun i => f (g i) % H.q := fun y g e l => by
    refine cut_has h ht (fun i => ?_) (fun i => b _) fun i hi => z _ (by have := l i; omega)
    rw [dig_and, hm]
    dsimp only
    split_ifs with c
    · rw [show 18446744073709551615 = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e]
    · rw [z _ (by have := l i; omega), Nat.and_zero]
  have lt : ∀ a, a % H.q < 2 ^ 23 := fun a => (Nat.mod_lt _ (by have := h.1; omega)).trans h.2.1
  have p : 2 ^ s ≤ 2 ^ 64 := Nat.pow_le_pow_right two_pos hs
  have top : ∀ a, 2 ^ s * (a % H.q) ≤ 2 ^ 64 * 2 ^ 23 := fun a => Nat.mul_le_mul p (lt a).le
  have := (part x (2 * ·) (fun i => (dig_even x i).trans (hx _)) fun i => le_rfl).add
    ((part (x >>> 64) (2 * · + 1) (fun i => (dig_odd x i).trans (hx _)) fun i => Nat.le_succ _).mul (2 ^ s)
      fun i => (top _).trans_lt (by norm_num)) fun i => by have := top (f (2 * i + 1)); have := lt (f (2 * i)); omega
  rwa [mul_comm, ← Nat.shiftLeft_eq] at this

theorem reduce_low (h : H.Sized) (hm : Has 128 m fun i => if i < 256 then 18446744073709551615 else 0)
    (ht : Has 128 t fun i => if i < 256 then 2251799813685247 else 0) (hx : Has 64 x f) (b : ∀ i, f i < 2 ^ 53) (z : ∀ i, 512 ≤ i → f i = 0) :
    Has 64 (reduce H m t 64 x) fun i => f i % H.q := fun i => by
  have lt : ∀ a, a % H.q < 2 ^ 64 := fun a => (Nat.mod_lt _ (by have := h.1; omega)).trans (h.2.1.trans (by norm_num))
  have a := reduce_has h hm ht hx b z le_rfl (i / 2)
  obtain e | e : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
  · rw [e, ← dig_even, a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt _)]
  · rw [e, ← dig_high, a, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (lt _), zero_add]

theorem powersK_spec {q : ℕ} (hq : q < 2 ^ 23) (y : ℕ) : ∀ n p, p < q → ∀ i, dig 32 (powersK q y n p) i < q ∧
    (dig 32 (powersK q y n p) i : ZMod q) = if i < n then (p : ZMod q) * y ^ i else 0
  | 0, p, hp, i => by simp [show powersK q y 0 p = 0 from rfl, dig_eq]; omega
  | n + 1, p, hp, i => by
    rw [show powersK q y (n + 1) p = p + powersK q y n (p * y % q) <<< 32 from rfl, dig_cons (by omega)]
    cases i with
    | zero => simpa using hp
    | succ i =>
      have := powersK_spec hq y n (p * y % q) (Nat.mod_lt _ (by omega)) i
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.add_lt_add_iff_right]
      refine ⟨this.1, this.2.trans ?_⟩
      split_ifs
      · simp [pow_succ']; ring
      · rfl

theorem mix_has : ∀ (a r : List ℕ), (∀ x ∈ a, x < 2 ^ 23) → (∀ y ∈ r, ∀ v, dig 64 y v < 2 ^ 23) → a.length ≤ 100 →
    Has 64 (mix a r) (fun v => (List.zipWith (fun x y => x * dig 64 y v) a r).sum) ∧
      ∀ v, (List.zipWith (fun x y => x * dig 64 y v) a r).sum ≤ a.length * 2 ^ 46
  | [], _, _, _, _ => by simpa [show ∀ r, mix [] r = 0 from fun _ => rfl] using Has.zero
  | _ :: _, [], _, _, _ => by simpa [show ∀ x a, mix (x :: a) [] = 0 from fun _ _ => rfl] using Has.zero
  | x :: a, y :: r, ha, hr, l => by
    obtain ⟨h1, h2⟩ := mix_has a r (fun z h => ha z (.tail _ h)) (fun z h => hr z (.tail _ h)) (by simp at l; omega)
    have one : ∀ v, x * dig 64 y v ≤ 2 ^ 46 := fun v => (Nat.mul_le_mul (ha x (.head _)).le (hr y (.head _) v).le).trans (by norm_num)
    simp only [List.length_cons, List.zipWith_cons_cons, List.sum_cons] at l ⊢
    rw [show mix (x :: a) (y :: r) = x * y + mix a r from rfl]
    have two : ∀ v, x * dig 64 y v + (List.zipWith (fun x y => x * dig 64 y v) a r).sum < 2 ^ 64 := fun v => by
      have := one v; have := h2 v; omega
    exact ⟨((Has.self 64 y).mul x fun v => (one v).trans_lt (by norm_num)).add h1 two, fun v => by have := one v; have := h2 v; omega⟩

theorem horner_spec {q : ℕ} (hq : q < 2 ^ 23) (z : ℕ) : ∀ (c : List ℕ) p, p < q → (∀ y ∈ c, ∀ v, dig 64 y v < 2 ^ 23) → c.length ≤ 100 → ∀ v,
    dig 64 (horner q z c p) v ≤ c.length * 2 ^ 46 ∧ ((∀ y ∈ c, dig 64 y v = 0) → dig 64 (horner q z c p) v = 0) ∧
    (dig 64 (horner q z c p) v : ZMod q) = p * ∑ k ∈ range c.length, (dig 64 (c.getD k 0) v : ZMod q) * z ^ k
  | [], p, _, _, _, v => by simp [show horner q z [] p = 0 from rfl, dig_eq]
  | y :: c, p, hp, hc, l, v => by
    have ih := horner_spec hq z c (p * z % q) (Nat.mod_lt _ (by omega)) (fun x h => hc x (.tail _ h)) (by simp at l; omega)
    have one : ∀ v, p * dig 64 y v ≤ 2 ^ 46 := fun v => (Nat.mul_le_mul (hp.trans hq).le (hc y (.head _) v).le).trans (by norm_num)
    simp only [List.length_cons] at l ⊢
    have two : ∀ v, p * dig 64 y v + dig 64 (horner q z c (p * z % q)) v < 2 ^ 64 := fun v => by have := one v; have := (ih v).1; omega
    rw [show horner q z (y :: c) p = p * y + horner q z c (p * z % q) from rfl,
      ((Has.self 64 y).mul p fun v => (one v).trans_lt (by norm_num)).add (Has.self 64 _) two v]
    dsimp only
    refine ⟨by have := one v; have := (ih v).1; omega, fun h => by rw [h y (.head _), (ih v).2.1 fun x a => h x (.tail _ a)]; rfl, ?_⟩
    rw [Nat.cast_add, (ih v).2.2, sum_range_succ', mul_add, mul_sum, mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ZMod.natCast_mod, Nat.cast_mul, pow_zero, mul_one]
    exact congrArg (· + _) (sum_congr rfl fun k _ => by ring)

end Aggregate.Honest.Packed
