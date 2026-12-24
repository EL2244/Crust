import Moulin.Statement.Test
import Moulin.Statement.Lift
/-! # What key generation and share conversion open

The key is shared modulo `P`, and responses need shares of `s₁` modulo `q`. Each key generation and each resharing therefore
opens `s₁` under wide integer masks, then a late seed, and then 21 random sums of `s₁` under wide masks, which test the
new shares. Key generation also opens the two bits of the key test and `t`, the latter modulo `P` with its quotient by `q`
under a mask of 20 bits. `Moulin.IdealSigner` shows these values to the adversary, and its bound pays for them. -/
noncomputable section
namespace Moulin
open Common Finset Classical

/-- The deviation of the wide masks, about `2^36.9`. -/
def wideWidth : ℝ := Sampler.spread 13.2 (Sampler.weights 13 0)
/-- The late seed `sd`. -/
abbrev LateSeed := Fin 12 → Fp
/-- The seed `ρ` of the matrix: the first ten values of the late seed as one number in base `P`, cut to 32 bytes. -/
def LateSeed.rho (sd : LateSeed) : Rho := fun i =>
  .ofNat 256 ((∑ j : Fin 10, (sd (j.castLE (by decide))).val * P ^ j.val) / 256 ^ i.val)
/-- The bytes that give 21 vectors of weights in `[-128, 128)`. -/
abbrev Weights := Fin 21 → Vec 5 (Fin 256)
/-- The 21 weighted sums of `s₁`. -/
def weigh (g : Weights) (s₁ : Vec 5 ℤ) (l : Fin 21) : ℤ := ∑ i, ((g l i).val - 128 : ℤ) * s₁ i
/-- The mask of the quotient of `A s₁ + s₂` by `q`. -/
abbrev QuotientMask := Vec 6 (Fin (2 ^ 20))
/-- `A s₁ + s₂ + q m` modulo `P`, with the entries of `A` centred. -/
def maskedImage (A : Mat) (s : Pair) (m : QuotientMask) : Vec 6 Fp := fun c =>
  (∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat + s.2 c + q * (m c).val : ℤ)
/-- The two bits of the key test as the MPC computes them, on residues modulo `P`. -/
def testBits (s : Pair) : Bool × Bool :=
  (decide ((paired 1 16 s s 0 : Fp).val ≤ 181888), decide ((sides (paired 1 16 s s · ^ 2) : Fp).val ≤ 3184000000))
/-- The parties keep the key if both bits are 1 and each coefficient of the opened vector is below `2^20 q`. -/
def Kept (b : Bool × Bool) (t' : Vec 6 Fp) : Prop := b = (true, true) ∧ ∀ c, (t' c).val < 2 ^ 20 * q
/-- `t` from the opened vector. -/
def reduceQ (t' : Vec 6 Fp) : Vec 6 Fq := fun c => ((t' c).val : ℕ)
end Moulin
