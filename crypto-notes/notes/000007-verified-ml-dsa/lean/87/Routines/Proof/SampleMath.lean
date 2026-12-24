import Fips.Ball
import Basic.Bytes
/-! SampleInBall in two phases: the accepted bytes first, then the swaps. -/
namespace MlDsa.Pf
open Sig

/-- The byte j joins the accepted ones. -/
def take1 (l : List Nat) (j : Nat) : List Nat := if l.length < 60 ∧ j ≤ l.length + 196 then l ++ [j] else l
/-- The accepted bytes among f 0, …, f (t - 1). -/
def accepted (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | t + 1 => take1 (accepted f t) (f t)
/-- The coefficients after the first n swaps. -/
def swaps (sign : Nat → Bool) (l : List Nat) : Nat → Nat → Int
  | 0 => fun _ => 0
  | n + 1 => if n < l.length then sibStep (swaps sign l n) (196 + n) (l.getD n 0) (sign n) else swaps sign l n

theorem accepted_eq (f : Nat → Nat) (t : Nat) : accepted f t = ((List.range t).map f).foldl take1 [] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [accepted, ih, List.range_succ, List.map_append, List.foldl_append]; rfl
theorem accepted_inv (f : Nat → Nat) (t : Nat) :
    (accepted f t).length ≤ 60 ∧ ∀ n, n < (accepted f t).length → (accepted f t).getD n 0 ≤ 196 + n := by
  induction t with
  | zero => exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ t ih =>
    rw [accepted, take1]
    split
    · next c =>
      refine ⟨by simp; omega, fun n hn => ?_⟩
      by_cases e : n < (accepted f t).length
      · have := ih.2 n e
        rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left e, ← List.getD_eq_getElem?_getD]
      · have : n = (accepted f t).length := by simp at hn; omega
        subst this
        simp [List.getD_eq_getElem?_getD]; omega
    · exact ih

theorem swaps_append (sign : Nat → Bool) (l : List Nat) (j n : Nat) (h : n ≤ l.length) :
    swaps sign (l ++ [j]) n = swaps sign l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [swaps, swaps, ih (by omega), if_pos (by simp; omega), if_pos (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
theorem swaps_end (sign : Nat → Bool) (l : List Nat) (n : Nat) (h : l.length ≤ n) : swaps sign l n = swaps sign l l.length := by
  induction n with
  | zero => rw [show l.length = 0 by omega]
  | succ n ih =>
    by_cases e : l.length = n + 1
    · rw [e]
    · rw [swaps, if_neg (by omega), ih (by omega)]
theorem foldl_full (bs l : List Nat) (h : l.length = 60) : bs.foldl take1 l = l := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, take1, if_neg (by omega), ih]

theorem loop_eq (sign : Nat → Bool) (bs l : List Nat) (h : l.length ≤ 60) :
    (sibLoop sign bs (196 + l.length) (swaps sign l l.length)).1 =
      swaps sign (bs.foldl take1 l) (bs.foldl take1 l).length := by
  induction bs generalizing l with
  | nil => rfl
  | cons j bs ih =>
    rw [sibLoop]
    split
    · rw [foldl_full _ _ (by omega)]
    · rw [List.foldl_cons, take1]
      split
      · rw [if_neg (by omega)]; exact ih l h
      · rw [if_pos (by omega), ← ih (l ++ [j]) (by simp; omega)]
        have e : (l ++ [j]).length = l.length + 1 := by simp
        rw [e, swaps, if_pos (by omega), swaps_append _ _ _ _ (Nat.le_refl _),
          show 196 + l.length + Standards.Fips204.τ - 256 = l.length from (by omega : 196 + l.length + 60 - 256 = l.length), Nat.add_assoc]
        simp [List.getD_eq_getElem?_getD]

theorem loop_accepted (sign : Nat → Bool) (f : Nat → Nat) (t : Nat) :
    (sibLoop sign ((List.range t).map f) 196 fun _ => 0).1 = swaps sign (accepted f t) 60 := by
  rw [swaps_end _ _ _ (accepted_inv f t).1, accepted_eq]
  exact loop_eq sign _ [] (Nat.zero_le _)

theorem swaps_tern (sign : Nat → Bool) (l : List Nat) (n k : Nat) :
    swaps sign l n k = -1 ∨ swaps sign l n k = 0 ∨ swaps sign l n k = 1 := by
  induction n generalizing k with
  | zero => exact .inr (.inl rfl)
  | succ n ih =>
    rw [swaps]
    split
    · unfold sibStep
      split
      · split <;> simp
      · split <;> exact ih _
    · exact ih k
theorem swaps_zero (sign : Nat → Bool) (l : List Nat) (hl : ∀ n, n < l.length → l.getD n 0 ≤ 196 + n) (n k : Nat)
    (h : 196 + n ≤ k) : swaps sign l n k = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [swaps]
    split
    · next c =>
      have := hl n c
      unfold sibStep
      rw [if_neg (by omega), if_neg (by omega)]; exact ih (by omega)
    · exact ih (by omega)

/-- Bit i of the first eight bytes. -/
theorem sign_bit (b : List Nat) (hb : ∀ k, b.getD k 0 < 256) (i : Nat) (hi : i < 64) :
    Num.le b 0 8 / 2 ^ i % 2 = if (b.getD (i / 8) 0).testBit (i % 8) then 1 else 0 := by
  have key : ∀ n, i < 8 * n → Num.le b 0 n / 2 ^ i % 2 = b.getD (i / 8) 0 / 2 ^ (i % 8) % 2 := by
    have lt : ∀ n, Num.le b 0 n < 2 ^ (8 * n) := by
      intro n
      induction n with
      | zero => exact Nat.one_pos
      | succ n ih =>
        have := hb (0 + n)
        rw [Num.le, show 256 ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul], Nat.mul_succ, Nat.pow_add]
        calc _ < 2 ^ (8 * n) + b.getD (0 + n) 0 * 2 ^ (8 * n) := by omega
          _ = 2 ^ (8 * n) * (b.getD (0 + n) 0 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ (8 * n)), Nat.add_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h
      rw [Num.le, show 256 ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul], Nat.zero_add]
      by_cases c : i < 8 * n
      · rw [← ih c, show 8 * n = i + 1 + (8 * n - i - 1) by omega, Nat.pow_add, Nat.pow_succ,
          show ∀ x y z : Nat, x * (y * 2 * z) = y * (2 * (x * z)) from fun x y z => by ac_rfl,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
      · have e : i / 8 = n := by omega
        have e2 : i = 8 * n + i % 8 := by omega
        rw [e]
        conv => lhs; rw [e2, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (lt n), Nat.zero_add]
  rw [key 8 hi, Nat.testBit_eq_decide_div_mod_eq]
  generalize b.getD (i / 8) 0 / 2 ^ (i % 8) = x
  simp only [decide_eq_true_eq]
  split <;> omega
end MlDsa.Pf
