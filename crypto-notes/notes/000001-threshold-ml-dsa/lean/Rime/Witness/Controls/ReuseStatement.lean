import Rime.Witness.HonestStatement
import Common.Tools.RingSlots
/-! # Rime: two answers on one nonce give the key

Breaks of Rime/Witness/ControlsStatement.lean shows that two answers on one nonce under two challenges can be reached once a rule of single use (V11) is off, and
Single that they cannot with the rules on. This file says what they give. The other T - 1 signers of the session know the pair masks of the signer and their own shares. A
written formula, two transforms and 256 divisions for each ring element, then gives s₁ modulo q, if the difference of the challenges is a unit of the ring. The
rest of the key is t - A s₁. No claim bounds the chance that one attempt is answered twice, or that the difference is a unit. -/
open Common Rime.Model
noncomputable section
namespace Rime.Witness.Controls.Reuse
open Classical Finset Function Shared.Games Common Common.Slots
variable {ρ : Row} {W : World ρ.n}

/-- c - c' is not 0 at any root of X^256 + 1 modulo q. -/
def Apart (c c' : Challenge) : Prop := ∀ m, ev (rt m) (fun k => ((c k - c' k : ℤ) : Fq)) ≠ 0
/-- The quotient u / (c - c'), by the values at the 256 roots. -/
def divide (c c' : Challenge) (u : Vec 5 Fq) : Vec 5 Fq := fun p =>
  (256 : Fq)⁻¹ * ∑ m, ev (rt m) (elt u p.divNat) / ev (rt m) (fun k => ((c k - c' k : ℤ) : Fq)) * (rt m)⁻¹ ^ p.modNat.val
/-- The masks of signer i under a label, from the pair keys as the other signers of S hold them. -/
def known (a : Fin ρ.n → Held (setting ρ W)) (i : Fin ρ.n) (S : SignerSet (setting ρ W)) (lab : Dig) : Vec 5 Fq :=
  ∑ j ∈ S.1.erase i, let m := maskOf (W.prf.use ((a j).pairKeys i) (.mask (pairNumber (G := setting ρ W) i j) lab)); if i < j then m else -m
/-- On the table τ, signer i answers attempt k of the values v with z, under the challenge c and the digest X of the session's challenges. -/
def Answers (τ : (z : Ora (signer ρ W)) → z.Ans) (a : Held (setting ρ W)) (S : SignerSet (setting ρ W)) (v : Masked.Values ρ) (k : Fin ρ.K)
    (X : Dig) (c : Challenge) (z : Vec 5 Fq) : Prop :=
  some z ∈ (fixed τ ((Masked.share a.toShare S v X k c).via (a.answer (T := signer ρ W)))).support
/-- On agreed keys, two answers on one nonce give the first part of the key. The right side reads nothing of signer i but its two answers. -/
def Key : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) τ g E (a : Fin ρ.n → Held (setting ρ W)) (S : SignerSet (setting ρ W)), Honest.Agreed g E a →
  ∀ i ∈ S.1, ∀ v k X X' c c' z z', Answers τ (a i) S v k X c z → Answers τ (a i) S v k X' c' z' → Apart c c' →
  modq (∑ C, (E C).1) = divide c c' ((z - known a i S (τ (.s (.mask X k)))) - (z' - known a i S (τ (.s (.mask X' k))))) +
    ∑ j ∈ S.1.erase i, (ρ.L : Fq)⁻¹ • modq (shareOf (a j).E j S).1
/-- Two challenges of SampleInBall that pass the filter are apart. -/
def Met : Prop := ∃ o o' : Out, admissible (sampleInBall o) ∧ admissible (sampleInBall o') ∧ Apart (sampleInBall o) (sampleInBall o')
end Rime.Witness.Controls.Reuse
