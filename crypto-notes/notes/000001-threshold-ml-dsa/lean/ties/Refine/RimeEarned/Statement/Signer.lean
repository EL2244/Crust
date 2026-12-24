import Refine.RimeEarned.Statement.Values
import Rust.RimeEarnedHeld.Funs
/-! # How a signer is read

A session reads a key through four inner calls, which give kappa_i, kappa_il, the rest for a set and the verdict of the test
Paired. A signer is read by what these calls give, and its test passes. The claims on Recover and Load say that the signers which they give can be read so. This reading ties neither the
kind of the secret to the row (but a piece of a fixed set passes its test on a row of this kind alone) nor these values to the public key. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.capped
namespace Refine.RimeEarned
/-- x holds f, whose rest has coefficients of size at most 2^29 den and 2^42, and whose share has coefficients of size at most 2^24. -/
def IsFormed (ρ : Row) (x : signer.Formed) (f : Formed) : Prop :=
  Holds (ρ.l + ρ.k) x.rest.val f.X ∧ Holds ρ.l x.answer.val f.Z ∧
    (∀ p < 256 * (ρ.l + ρ.k), |f.X p| ≤ 2 ^ 29 * ρ.den ∧ |f.X p| ≤ 2 ^ 42) ∧ ∀ p < 256 * ρ.l, |f.Z p| ≤ 2 ^ 24
/-- The call gives the specification's rest and share, or refuses if there are none. A process reads each such refusal as a fault. -/
def Forms (ρ : Row) : Res signer.Formed → Option Formed → Prop
  | .Ok x, some f => IsFormed ρ x f
  | .Err _, none => True
  | _, _ => False
structure IsSigner [rime_earned.Ext] (x : signer.Signer) (a : Signer) : Prop where
  (group : IsGroup x.g a.g) (party : x.i.val = a.i ∧ a.g.ρ.base ≤ a.i ∧ a.i < a.g.ρ.base + a.g.ρ.N)
  (own : signer.Signer.own x ⦃ k => bytes k.val = a.own ⦄)
  (pair : a.g.ρ.kind ≠ .fixed → ∀ l : U16, a.g.ρ.base ≤ l.val → l.val < a.g.ρ.base + a.g.ρ.N → l.val ≠ a.i →
    signer.Signer.pair x l ⦃ k => bytes k.val = a.pair l.val ⦄)
  (form : ∀ set : U64, a.g.ρ.Quorum set.val → a.i ∈ a.g.ρ.members set.val → signer.Signer.form x set ⦃ (Forms a.g.ρ · (a.form set.val)) ⦄)
  (sound : signer.Signer.sound x = ok true)
end Refine.RimeEarned
