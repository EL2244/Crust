import Graupel.Statement.Plain
import Graupel.Proof.Literals.Cosine
/-! # A good challenge exists -/
namespace Refine.Graupel.Witness
open Common _root_.Graupel Finset _root_.Graupel.Literals.Cosine

/-- An answer of H on which SampleInBall gives a good challenge. -/
def goodAnswer : Out := fun i => .ofNat 256 ([30, 39, 254, 103, 113, 13, 236, 0, 87, 125, 196, 157, 155, 75, 44, 144, 11, 5, 168, 82, 172, 130, 52, 30, 17, 118, 113, 132, 15, 55, 52, 18, 36, 21, 56, 168, 20, 96, 183, 10, 140, 135, 82, 2, 27, 39, 139, 164, 130, 43, 96, 46, 154, 3, 53, 62, 76].getD i 0)
/-- Its challenge: the bits of two numbers mark the coefficients 1 and -1. -/
def goodBall : Challenge := fun k =>
  if Nat.testBit 0x200200000000000001110040100800000000000841800402018004012040c k then 1
  else if Nat.testBit 0x280040000000010008000002800181420420001000000000190409008248820 k then -1 else 0
/-- The cosines, packed in 26 bits each for quick reading. -/
def packed : ℕ := Nat.ofDigits (2 ^ 26) COSN
def cos' (k : ℕ) : ℤ := ((packed >>> (26 * k) % 2 ^ 26 : ℕ) : ℤ) - 2 ^ 24
theorem cos_eq : ∀ k < 512, COS k = cos' k := by decide +kernel

theorem ball_eq : sampleInBall goodAnswer = goodBall := by
  have : ∀ k, sampleInBall goodAnswer k = goodBall k := by decide +kernel
  exact funext this
theorem energy_ok : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, polyMul goodBall (polyConj goodBall) k ^ 2 ≤ 1250 := by
  decide +kernel
theorem small_ok : ∀ k : Fin 128, k ≠ 0 → |autocorrelation goodBall k| ≤ 12 := by decide +kernel
theorem peak_ok : ∀ j : Fin 128, (∑ k, goodBall k * cos' (k * (2 * j + 1) % 512)).natAbs ^ 2 +
    (∑ k, goodBall k * cos' ((k * (2 * j + 1) + 384) % 512)).natAbs ^ 2 ≤ 392 * 2 ^ 48 := by decide +kernel
theorem weight_ok : #{k | goodBall k ≠ 0} = 49 := by decide +kernel

theorem good : GoodChallenge (sampleInBall goodAnswer) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [ball_eq]
  refine ⟨energy_ok, small_ok, fun j => ?_, by convert weight_ok⟩
  rw [squareAtRoot_eq]
  simp only [cos_eq _ (Nat.mod_lt _ (by decide))]
  simpa [Common.square, Fin.sum_univ_two] using peak_ok j
end Refine.Graupel.Witness
