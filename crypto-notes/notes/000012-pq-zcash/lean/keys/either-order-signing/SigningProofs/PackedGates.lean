import SigningProofs.FieldFacts
import SigningProofs.SampleInBall
/-! How the slot program states the byte rows: twenty products of bits are coefficients of one product in K. -/
namespace EitherOrderSigning.BallSampler
open Polynomial Finset
/-- on places without three terms in progression, coefficient 2 P k of the product is a k * b k -/
theorem diagonal {n} (f : (ZMod 2)[X]) (m : f.Monic) (P : Fin n → ℕ) (free : ∀ i j k, P i + P j = 2 * P k → i = k ∧ j = k)
    (small : ∀ i j, P i + P j < f.natDegree) (a b : Fin n → ZMod 2) (h : Fin f.natDegree → ZMod 2)
    (e : (∑ i, a i • AdjoinRoot.root f ^ P i) * (∑ j, b j • AdjoinRoot.root f ^ P j) = ∑ t, h t • AdjoinRoot.root f ^ t.val)
    (k) (t : Fin f.natDegree) (q : t.val = 2 * P k) : h t = a k * b k := by
  let c : Fin f.natDegree → ZMod 2 := fun t => ∑ i, ∑ j, if t = ⟨P i + P j, small i j⟩ then a i * b j else 0
  have s : ∑ t, c t • AdjoinRoot.root f ^ t.val = ∑ t, h t • AdjoinRoot.root f ^ t.val := by
    rw [← e, sum_mul_sum]
    simp only [c, sum_smul]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    simp [ite_smul, pow_add, smul_smul, mul_comm (b j)]
  have z := BinaryFields.pack f m (fun t => h t - c t) (by simp only [sub_smul, sum_sub_distrib, s, sub_self]) t
  rw [sub_eq_zero.1 z]
  have u : ∀ i j, (t = ⟨P i + P j, small i j⟩) ↔ (i = k ∧ j = k) := fun i j =>
    ⟨fun r => free i j k (by rw [← q, r]), fun ⟨x, y⟩ => Fin.ext (by rw [q, x, y, two_mul])⟩
  simp [c, u, ite_and]
def places : Fin 20 → ℕ := ![0, 1, 4, 6, 10, 15, 17, 18, 23, 25, 37, 38, 41, 43, 47, 52, 54, 55, 60, 62]
theorem places_ok : (∀ i j k, places i + places j = 2 * places k → i = k ∧ j = k) ∧ ∀ i j, places i + places j < 128 := by decide +kernel

/-- g lists the bits of a byte's hint at the places 2 P: the counter in 0..6, and the carry gates in 12..19 -/
def counter (g : ℕ → Bool) : ℕ := Nat.ofBits fun i : Fin 7 => g i
def into (g : ℕ → Bool) : ℕ → Bool | 0 => false | b + 1 => g (12 + b) ^^ into g b
def carries (g : ℕ → Bool) : ℕ := Nat.ofBits fun i : Fin 8 => into g (i + 1)
def Gates (be p : ℕ) (g : ℕ → Bool) : Prop :=
  (!into g 8 && !p.testBit 6) = (g 0 ^^ p.testBit 0) ∧ (∀ b < 6, (g b && !p.testBit b) = (g (b + 1) ^^ p.testBit (b + 1))) ∧
  ∀ b < 8, ((be.testBit b ^^ into g b) && ((decide (b < 6) && p.testBit b) ^^ into g b)) = g (12 + b)
/-- the gates are the rows, for the counter and the carries that the hint spells -/
theorem gates_iff (be p g) : counter g < 256 ∧ carries g < 256 ∧
    (Gates be p g ↔ CarryRow be (p % 64) (carries g) ∧ CountRow p (counter g) ((carries g).testBit 7)) := by
  have n : ∀ b < 7, (counter g).testBit b = g b := fun b l => Nat.testBit_ofBits_lt _ _ l
  have c : ∀ b < 8, (carries g).testBit b = into g (b + 1) := fun b l => Nat.testBit_ofBits_lt _ _ l
  have i : ∀ b < 8, cin (carries g) b = into g b := fun b l => by cases b; rfl; exact c _ (by omega)
  have l : counter g < 2 ^ 7 := Nat.ofBits_lt_two_pow _
  refine ⟨by omega, Nat.ofBits_lt_two_pow (n := 8) _, ?_⟩
  have r : CarryRow be (p % 64) (carries g) ↔ ∀ b < 8, ((be.testBit b ^^ into g b) && ((decide (b < 6) && p.testBit b) ^^ into g b)) = g (12 + b) :=
    forall₂_congr fun b l => by
      rw [i b l, c b l, into, show 64 = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow]; cases g (12 + b) <;> cases into g b <;> simp
  have w : (∀ b < 6, (p.testBit (b + 1) ^^ (counter g).testBit (b + 1)) = ((counter g).testBit b && !p.testBit b)) ↔
      ∀ b < 6, (g b && !p.testBit b) = (g (b + 1) ^^ p.testBit (b + 1)) :=
    forall₂_congr fun b l => by rw [n b (by omega), n (b + 1) (by omega), eq_comm, Bool.xor_comm]
  rw [r, Gates, CountRow, w, acc, n 0 (by omega), c 7 (by omega), Nat.testBit_lt_two_pow l, Bool.xor_comm (g 0)]
  exact ⟨fun ⟨x, y, z⟩ => ⟨z, x.symm, y, rfl⟩, fun ⟨z, x, y, _⟩ => ⟨x.symm, y, z⟩⟩
end EitherOrderSigning.BallSampler
#print axioms EitherOrderSigning.BallSampler.diagonal
#print axioms EitherOrderSigning.BallSampler.places_ok
#print axioms EitherOrderSigning.BallSampler.gates_iff
