import Faest.Proof.BitsLin
import Faest.Spec.Scheme
/-! `ConvertToVOLE` in closed form. -/
namespace Faest
open Ctx
variable {n : Nat}

theorem bvSum_two_mul (m : Nat) (f : Nat → BitVec n) :
    bvSum (2 * m) f = bvSum m fun i => f (2 * i) ^^^ f (2 * i + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 from rfl, bvSum_succ, bvSum_succ, ih, bvSum_succ,
      BitVec.xor_assoc]

theorem bvSum_succ' (m : Nat) (f : Nat → BitVec n) :
    bvSum (m + 1) f = f 0 ^^^ bvSum m fun i => f (i + 1) := by
  rw [Nat.add_comm m 1, bvSum_add, bvSum_succ, bvSum_zero]
  simp only [Nat.add_comm 1]
  simp

theorem halve_spec (m : Nat) (r : List (BitVec n)) (h : r.length = 2 * m) :
    (halve r).1.length = m ∧
    (∀ i, (halve r).1.getD i 0 = r.getD (2 * i) 0 ^^^ r.getD (2 * i + 1) 0) ∧
    (halve r).2 = bvSum m fun i => r.getD (2 * i + 1) 0 := by
  induction m generalizing r with
  | zero =>
    have : r = [] := List.eq_nil_of_length_eq_zero h
    subst this; simp [halve, bvSum_zero]
  | succ m ih =>
    match r, h with
    | a :: b :: r, h =>
      obtain ⟨h1, h2, h3⟩ := ih r (by simp at h; omega)
      refine ⟨by simp [halve, h1], ?_, ?_⟩
      · intro i
        cases i with
        | zero => simp [halve]
        | succ i =>
          have := h2 i
          simp only [halve, List.getD_cons_succ, this, show 2 * (i + 1) = 2 * i + 1 + 1 from rfl]
      · rw [bvSum_succ']
        simp only [halve, h3, show ∀ i, 2 * (i + 1) = 2 * i + 1 + 1 from fun _ => rfl,
          List.getD_cons_succ]
        simp

theorem convert_snd_length (d : Nat) (r : List (BitVec n)) : (convert d r).2.length = d := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih => simp [convert, ih]

theorem convert_spec (d : Nat) (r : List (BitVec n)) (h : r.length = 2 ^ d) :
    (convert d r).1 = bvSum (2 ^ d) (fun j => r.getD j 0) ∧
    ∀ b, b < d → (convert d r).2.getD b 0 =
      bvSum (2 ^ d) fun j => if j.testBit b then r.getD j 0 else 0 := by
  induction d generalizing r with
  | zero =>
    refine ⟨?_, fun b hb => by omega⟩
    match r, h with
    | [a], _ => simp [convert, bvSum_succ, bvSum_zero]
  | succ d ih =>
    have hl : r.length = 2 * 2 ^ d := by rw [h, Nat.pow_succ]; omega
    obtain ⟨h1, h2, h3⟩ := halve_spec _ r hl
    obtain ⟨i1, i2⟩ := ih (halve r).1 h1
    have e : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    refine ⟨?_, ?_⟩
    · simp only [convert]; rw [i1, e, bvSum_two_mul]; exact bvSum_congr fun i _ => h2 i
    · intro b hb
      rw [e, bvSum_two_mul]
      cases b with
      | zero =>
        simp only [convert, List.getD_cons_zero, h3]
        refine bvSum_congr fun i _ => ?_
        have a1 : (2 * i).testBit 0 = false := by simp
        have a2 : (2 * i + 1).testBit 0 = true := by simp
        rw [a1, a2]; simp
      | succ b =>
        simp only [convert, List.getD_cons_succ]
        rw [i2 b (by omega)]
        refine bvSum_congr fun i _ => ?_
        have a1 : (2 * i).testBit (b + 1) = i.testBit b := by
          rw [Nat.testBit_succ]; congr 1; omega
        have a2 : (2 * i + 1).testBit (b + 1) = i.testBit b := by
          rw [Nat.testBit_succ]; congr 1; omega
        rw [a1, a2, h2]; cases i.testBit b <;> simp

theorem two_mul_xor (i x : Nat) : (2 * i) ^^^ x = 2 * (i ^^^ x / 2) + x % 2 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero => simp only [Nat.testBit_zero, Nat.xor_mod_two_eq_one]; simp
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show 2 * i / 2 = i by omega, show (2 * (i ^^^ x / 2) + x % 2) / 2 = i ^^^ x / 2 by omega,
      Nat.testBit_xor]

theorem two_mul_succ_xor (i x : Nat) : (2 * i + 1) ^^^ x = 2 * (i ^^^ x / 2) + (1 - x % 2) := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero => simp only [Nat.testBit_zero, Nat.xor_mod_two_eq_one]; simp; omega
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show (2 * i + 1) / 2 = i by omega,
      show (2 * (i ^^^ x / 2) + (1 - x % 2)) / 2 = i ^^^ x / 2 by omega, Nat.testBit_xor]

/-- XOR with a fixed index permutes `[0, 2^d)`. -/
theorem bvSum_xor_perm (d x : Nat) (hx : x < 2 ^ d) (f : Nat → BitVec n) :
    bvSum (2 ^ d) (fun j => f (j ^^^ x)) = bvSum (2 ^ d) f := by
  induction d generalizing x f with
  | zero =>
    have : x = 0 := by omega
    subst this; simp
  | succ d ih =>
    have e : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    rw [e, bvSum_two_mul, bvSum_two_mul,
      ← ih (x / 2) (by omega) fun i => f (2 * i) ^^^ f (2 * i + 1)]
    refine bvSum_congr fun i _ => ?_
    simp only [two_mul_xor, two_mul_succ_xor]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> simp [BitVec.xor_comm]

/-- Equation (1): the verifier's column, for any value at the hidden position. -/
theorem convert_verifier (d x : Nat) (hx : x < 2 ^ d) (a : Nat → BitVec n) (b : Nat) (hb : b < d) :
    (convert d ((List.range (2 ^ d)).map fun j => if j = 0 then 0 else a (j ^^^ x))).2.getD b 0 =
      (bvSum (2 ^ d) fun j => if j.testBit b then a j else 0) ^^^
        if x.testBit b then bvSum (2 ^ d) a else 0 := by
  rw [(convert_spec d _ (by simp)).2 b hb]
  have h1 : (bvSum (2 ^ d) fun j => if j.testBit b then
        ((List.range (2 ^ d)).map fun j => if j = 0 then 0 else a (j ^^^ x)).getD j 0 else 0) =
      bvSum (2 ^ d) fun j => (fun k => if (k ^^^ x).testBit b then a k else 0) (j ^^^ x) := by
    refine bvSum_congr fun j hj => ?_
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    by_cases h0 : j = 0
    · subst h0; simp
    · simp [List.getD_eq_getElem?_getD, hj, h0]
  rw [h1.trans (bvSum_xor_perm d x hx fun k => if (k ^^^ x).testBit b then a k else 0)]
  cases hb' : x.testBit b
  · simp [Nat.testBit_xor, hb']
  · simp only [ite_true]
    rw [← bvSum_xor]
    refine bvSum_congr fun j _ => ?_
    rw [Nat.testBit_xor, hb']; cases j.testBit b <;> simp

/-- The verifier's column does not read the hidden position. -/
theorem convert_verifier_congr (d x : Nat) (hx : x < 2 ^ d) (a a' : Nat → BitVec n)
    (h : ∀ j, j < 2 ^ d → j ≠ x → a j = a' j) :
    ((List.range (2 ^ d)).map fun j => if j = 0 then 0 else a (j ^^^ x)) =
      (List.range (2 ^ d)).map fun j => if j = 0 then 0 else a' (j ^^^ x) := by
  refine List.map_congr_left fun j hj => ?_
  by_cases h0 : j = 0
  · simp [h0]
  · simp only [h0, ite_false]
    refine h _ (Nat.xor_lt_two_pow (List.mem_range.1 hj) hx) fun e => h0 ?_
    have := congrArg (· ^^^ x) e
    simpa [Nat.xor_assoc] using this

/-- Indexing into a concatenation of blocks. -/
theorem getD_flatten {α : Type} (z : α) (ll : List (List α)) (s : Nat → Nat) (h0 : s 0 = 0)
    (hs : ∀ i, i < ll.length → s (i + 1) = s i + (ll.getD i []).length) (i b : Nat)
    (hi : i < ll.length) (hb : b < (ll.getD i []).length) :
    ll.flatten.getD (s i + b) z = (ll.getD i []).getD b z := by
  induction ll generalizing s i with
  | nil => simp at hi
  | cons l ll ih =>
    have h1 := hs 0 (by simp)
    simp only [List.getD_cons_zero, h0, Nat.zero_add] at h1
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hb
      simp [h0, List.getD_eq_getElem?_getD, List.getElem?_append_left hb]
    | succ i =>
      have mono : ∀ k, k ≤ ll.length → l.length ≤ s (k + 1) := by
        intro k hk
        induction k with
        | zero => exact Nat.le_of_eq h1.symm
        | succ k ihk => have := hs (k + 1) (by simp; omega); have := ihk (by omega); omega
      simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ] at hb ⊢
      have := ih (fun k => s (k + 1) - l.length) (by simp [h1]) (fun k hk => by
        have := hs (k + 1) (by simp; omega)
        have := mono k (by omega)
        simp only [List.getD_cons_succ] at *; omega) i (by omega) hb
      have hm := mono i (by omega)
      rw [← this, List.flatten_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega)]
      congr 2; omega

end Faest
