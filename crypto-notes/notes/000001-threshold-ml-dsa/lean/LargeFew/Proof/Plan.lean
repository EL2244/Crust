import LargeFew.Statement.Claims
import LargeTables.Proof.Signer.Large

/-! # The steps of the theorem over the ideal steps -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits smoothFactor)
open LargeTables (loss)
open LargeTables.Signer (Keeps)

/-! ## Any program on the vault for large groups that keeps the rules -/
section Vault
variable {p : LargeTables.Profile}
/-- The game of a program that returns a forgery and a flag. -/
def flagged (c : LargeTables.Code p ((Bytes × Sig) × Prop)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), ok), _) ← c.serve (LargeTables.keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ ok)
/-- On each path the flag holds only if the vault has shown a key and no complete list holds the message. -/
def Tells : LargeTables.Code p ((Bytes × Sig) × Prop) → Prop → List Bytes → Prop
  | .ret r, keyed, log => r.2 → keyed ∧ r.1.1 ∉ log
  | .draw _ k, keyed, log => ∀ b, Tells (k b) keyed log
  | .ask (.inr .key) k, keyed, log => ∀ r : Option Public, Tells (k r) (keyed ∨ r ≠ none) log
  | .ask (.inr (.complete l)) k, keyed, log => ∀ r, Tells (k r) keyed (l.msg :: log)
  | .ask _ k, keyed, log => ∀ r, Tells (k r) keyed log
end Vault
/-- The theorem for large groups, for any such program. -/
def StepVault : Prop := ∀ (p : LargeTables.Profile) (Q : ℕ) (c : LargeTables.Code p ((Bytes × Sig) × Prop)) (h m : ℕ), p.Ok → Q ≤ 2 ^ 65 →
  (∀ H k, Keeps Q H k c {}) → Tells c False [] → Law.Calls Sum.isLeft c (h + 544 * m) → Law.Calls (!Sum.isLeft ·) c (32 * m) →
  Pr (flagged c) ≤ bits 217 + bits 299 + (h + 2 ^ 18 * (m + 1)) * (m + 1) * bits 490 + 32 * m * p.luck + smoothFactor ^ Q * (Q * bits 166) +
    smoothFactor ^ (3 * Q) * Real.exp (Q * loss) *
      (World.rom.nma65 true (toNma (LargeTables.bare p) (Prod.fst <$> c)) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512) ^ (1 - 1 / 256 : ℝ)

variable {p : Profile} (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ)
/-- The adversary with its book and the adapter, and the flag of the game. -/
def adapted (A : Adversary p (Bytes × Sig)) : LargeTables.Code p.makers ((Bytes × Sig) × Prop) :=
  (fun r => (r.1.1, r.1.2.key ≠ none ∧ r.1.1.1 ∉ r.1.2.signed)) <$> (around C Cs Q A).serve adapt {}
/-- The adapter on the vault for large groups is the vault here, but for later names and until H₊ is called on seeds that have not shown. -/
def StepAdapt : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  Bounded C Cs → A.Calls h m →
  Pr (game C Cs Q A) ≤ bits 217 + smoothFactor ^ ((p.N - 1) * Q) * (m * bits 256 + Pr (flagged (adapted C Cs Q A)))
/-- The rules of the vault for large groups hold. -/
def StepKeeps : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Adversary p (Bytes × Sig)) H k,
  Bounded C Cs → Keeps Q H k (adapted C Cs Q A) {}
def StepTells : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Adversary p (Bytes × Sig)), Tells (adapted C Cs Q A) False []
def StepCounts : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ), A.Calls h m →
  Law.Calls Sum.isLeft (adapted C Cs Q A) (h + 544 * m) ∧ Law.Calls (!Sum.isLeft ·) (adapted C Cs Q A) (32 * m)

end LargeFew
