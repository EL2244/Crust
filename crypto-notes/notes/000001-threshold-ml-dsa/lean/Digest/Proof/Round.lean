import Digest.Statement

/-!
# Rounding

The words of an entry give back the 24 bits that rounding keeps of each coefficient, and these give
the coefficient up to a remainder from 0 to ρ.
-/

namespace Digest

open Finset

/-! ## Numbers in base B -/

theorem sum_digits_succ (B n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ range (n + 1), f k * B ^ k = f 0 + B * ∑ k ∈ range n, f (k + 1) * B ^ k := by
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  rw [add_comm]; congr 1
  exact sum_congr rfl fun k _ => by ring

theorem sum_digits_lt (B n : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < B) : ∑ k ∈ range n, f k * B ^ k < B ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have := ih (fun k => f (k + 1)) fun k => hf _
    have h0 := hf 0
    rw [sum_digits_succ, pow_succ']
    nlinarith

theorem sum_digits_digit (B n : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < B) (j : ℕ) (hj : j < n) :
    (∑ k ∈ range n, f k * B ^ k) / B ^ j % B = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have h0 := hf 0
    rw [sum_digits_succ]
    cases j with
    | zero => simp [Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0,
        zero_add, ih (fun k => f (k + 1)) (fun k => hf _) j (by omega)]

theorem sum_nibbles (y : ℕ) (hy : y < 2 ^ 24) : ∑ b ∈ range 6, y / 16 ^ b % 16 * 16 ^ b = y := by
  simp only [sum_range_succ, range_zero, sum_empty]
  omega

/-! ## One coefficient -/

theorem code_lt {z : ℕ} (h : z ≤ 1048182) : code z < 2 ^ 20 := by unfold code; split_ifs <;> omega

theorem uncode_code {z : ℕ} (h : z ≤ 1048182) : uncode (code z) = z := by
  unfold uncode code; split_ifs <;> omega

/-- Rounding keeps 24 bits, and drops at most ρ. -/
theorem round_spec {x : ℕ} (hx : x < P) :
    roundDown x < 2 ^ 24 ∧ roundUp (roundDown x) ≤ x ∧ x ≤ roundUp (roundDown x) + ρ := by
  have hP : P = 69201603452929 := by decide
  have hΩ : Ω = 67083712 := by decide
  have ht : x / Ω ≤ 1048182 := by rw [hΩ]; omega
  have hm : x % Ω / 64 ≤ 1048182 := by rw [hΩ]; omega
  have h1 := code_lt ht
  have h2 := code_lt hm
  have h3 := uncode_code ht
  have h4 := uncode_code hm
  have e1 : roundDown x % 16 = code (x % Ω / 64) / 2 ^ 16 := by unfold roundDown; omega
  have e2 : roundDown x / 16 = code (x / Ω) := by unfold roundDown; omega
  have h5 : uncode (code (x % Ω / 64) / 2 ^ 16 * 2 ^ 16) + code (x % Ω / 64) % 2 ^ 16 = x % Ω / 64 := by
    unfold uncode at h4 ⊢; omega
  refine ⟨by omega, ?_, ?_⟩ <;>
    (rw [roundUp, e1, e2, h3, hΩ]; rw [hΩ] at h5; try unfold ρ
     omega)

/-! ## Words -/

theorem entry_spec : ∀ (t : Row) (g : Fin 6), Used t g → entry t g < 107 ∧ place (entry t g) = (t, g) := by
  decide

/-- Nibble k of word 16 b + w of entry e is nibble b of the rounded coefficient 16 w + k. -/
theorem nibble_toWords (S : Value) (e b w k : ℕ) (he : e < 107) (hb : b < 6) (hw : w < 16) (hk : k < 16) :
    (toWords S (.ofNat _ (96 * e + 16 * b + w))).toNat / 16 ^ k % 16 =
      roundDown (S (place e).1 (place e).2 (.ofNat _ (16 * w + k))).val / 16 ^ b % 16 := by
  have hi : 96 * e + 16 * b + w < 10272 := by omega
  have e0 : Fin.ofNat 10272 (96 * e + 16 * b + w) = ⟨_, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  have e1 : (96 * e + 16 * b + w) / 96 = e := by omega
  have e2 : (96 * e + 16 * b + w) % 96 / 16 = b := by omega
  have e3 : (96 * e + 16 * b + w) % 16 = w := by omega
  have lt : ∀ y : ℕ, y % 16 < 16 := fun y => Nat.mod_lt _ (by decide)
  rw [e0, toWords]
  simp only [e1, e2, e3, BitVec.toNat_ofNat]
  rw [show 2 ^ 64 = 16 ^ 16 by norm_num, Nat.mod_eq_of_lt (sum_digits_lt 16 16 _ fun _ => lt _)]
  exact sum_digits_digit 16 16 _ (fun _ => lt _) k hk

theorem ofWords_toWords (S : Value) (t : Row) (g : Fin 6) (h : Used t g) (u : Fin 256) :
    ofWords (toWords S) t g u = (roundUp (roundDown (S t g u).val) : ℕ) := by
  obtain ⟨he, hp⟩ := entry_spec t g h
  obtain ⟨u, hu⟩ := u
  have e4 : Fin.ofNat 256 (16 * (u / 16) + u % 16) = ⟨u, hu⟩ := Fin.ext (by rw [Fin.val_ofNat]; show _ = u; omega)
  have key : ∑ b ∈ range 6, (toWords S (.ofNat _ (96 * entry t g + 16 * b + u / 16))).toNat /
      16 ^ (u % 16) % 16 * 16 ^ b = roundDown (S t g ⟨u, hu⟩).val := by
    rw [← sum_nibbles _ (round_spec (ZMod.val_lt (S t g ⟨u, hu⟩))).1]
    refine sum_congr rfl fun b hb => ?_
    rw [nibble_toWords S _ b _ _ he (mem_range.1 hb) (by omega) (by omega), hp, e4]
  simp only [ofWords, Matrix.of_apply, Poly.of_apply, if_pos h]
  rw [key]

theorem rounding : Rounding := by
  intro ι M s X hX
  refine ⟨hX, ?_⟩
  generalize ∑ j ∈ s, M j * red (X j) = S
  refine ⟨.of fun t g => .of fun u => ((S t g u).val - roundUp (roundDown (S t g u).val) : ℤ), fun t g h =>
    ⟨fun u => ?_, ?_⟩⟩
  · have := round_spec (ZMod.val_lt (S t g u))
    simp only [Matrix.of_apply, Poly.of_apply]
    omega
  · ext u
    rw [Poly.add_apply, ofWords_toWords S t g h]
    simp [red]

end Digest
