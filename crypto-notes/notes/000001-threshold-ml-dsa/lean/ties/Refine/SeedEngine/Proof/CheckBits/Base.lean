import Refine.SeedEngine.Proof.K
/-! # Lanes of elements of K

An element of K holds one bit for each of 256 lanes. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof

/-- Bit i of word w. -/
def kb (a : k.K) (w i : ℕ) : Bool := (a.val[w]!).val.testBit i
/-- Lane i, as zero or one in K. -/
def B (a : k.K) (i : ℕ) : K := ((bit a.val i).toNat : K)
/-- The point in lane i of the m planes from place s on. -/
def pt (m : ℕ) (x : List k.K) (s i : ℕ) : K := ∑ c ∈ range m, B x[s + c]! i * zeta m ^ c

theorem B_eq (a : k.K) (i : ℕ) : B a i = ((kb a (i / 64) (i % 64)).toNat : K) := by rw [B, bit_eq]; rfl
theorem B_at (a : k.K) (w : ℕ) {i : ℕ} (h : i < 64) : B a (64 * w + i) = ((kb a w i).toNat : K) := by
  rw [B_eq, show (64 * w + i) / 64 = w by omega, show (64 * w + i) % 64 = i by omega]
theorem elK_B (a : k.K) : elK a = ∑ i ∈ range 256, B a i * gen ^ i := by
  rw [elK_bits]; exact sum_congr rfl fun i _ => by rw [B_eq]; rfl
theorem toNat_xor (a b : Bool) : (((a ^^ b).toNat : ℕ) : K) = (a.toNat : K) + (b.toNat : K) := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]
theorem toNat_and (a b : Bool) : (((a && b).toNat : ℕ) : K) = (a.toNat : K) * (b.toNat : K) := by
  cases a <;> cases b <;> simp
theorem word_zero (w : ℕ) : (k.K.ZERO.val[w]!).val = 0 := by
  by_cases h : w < 4
  · interval_cases w <;> simp [k.K.ZERO, Array.repeat]
  · rw [getElem!_neg _ _ (by simpa using h)]; rfl
@[simp] theorem kb_zero (w i : ℕ) : kb k.K.ZERO w i = false := by rw [kb, word_zero]; simp
@[simp] theorem B_zero (i : ℕ) : B k.K.ZERO i = 0 := by rw [B_eq]; simp
theorem kb_out (a : k.K) {w : ℕ} (h : 4 ≤ w) (i : ℕ) : kb a w i = false := by
  rw [kb, getElem!_neg _ _ (by simpa using h)]; exact Nat.zero_testBit i
theorem eq_zero {a : k.K} (h : elK a = 0) : a = k.K.ZERO := elK_inj (h.trans elK_zero.symm)
theorem B_of_zero {a : k.K} (h : elK a = 0) (i : ℕ) : B a i = 0 := by rw [eq_zero h, B_zero]
/-- The sum, word by word. -/
theorem plus_words (a b : k.K) : k.K.plus a b ⦃ r => ∀ w < 4, r.val[w]! = a.val[w]! ^^^ b.val[w]! ⦄ := by
  unfold k.K.plus
  step*
  obtain ⟨_, _, _, _, ha⟩ := four a
  obtain ⟨_, _, _, _, hb⟩ := four b
  intro w hw
  simp only [ha, hb] at *
  interval_cases w <;> simp [*, UScalar.eq_equiv]
theorem plus_kb (a b : k.K) : k.K.plus a b ⦃ r => ∀ w i, kb r w i = (kb a w i ^^ kb b w i) ⦄ := by
  refine spec_mono (plus_words a b) fun r h w i => ?_
  by_cases hw : w < 4
  · rw [kb, h w hw, UScalar.val_xor, Nat.testBit_xor]; rfl
  · rw [kb_out _ (by omega), kb_out _ (by omega), kb_out _ (by omega)]; rfl
theorem plus_B (a b : k.K) : k.K.plus a b ⦃ r => ∀ i, B r i = B a i + B b i ⦄ :=
  spec_mono (plus_kb a b) fun r h i => by rw [B_eq, B_eq, B_eq, h, toNat_xor]
/-- A sum of planes times the powers of z is the sum of the lanes times the powers of x. -/
theorem planes_sum (m : ℕ) (x : List k.K) (s : ℕ) :
    ∑ c ∈ range m, zeta m ^ c * elK x[s + c]! = ∑ i ∈ range 256, gen ^ i * pt m x s i := by
  simp only [elK_B, pt, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => by ring

end Refine.SeedEngine.Batch.Proof.Bits
