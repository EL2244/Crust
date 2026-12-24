import OutsideTables.Statement.Claims
import MoulinTables.Proof.Join

/-! # The steps of the theorem over the ideal steps -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits smoothFactor)
open MoulinTables (Row floor Keeps)

/-! ## Any program on Frazil's vault that keeps the rules -/
section Vault
variable {p : MoulinTables.Profile}
/-- The game of a program that returns a forgery and a flag. -/
def flagged (c : MoulinTables.Code p ((Bytes × Sig) × Prop)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), ok), _) ← c.serve (MoulinTables.keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ ok)
/-- On each path the flag holds only if the vault has shown a key and no complete list holds the message. -/
def Tells : MoulinTables.Code p ((Bytes × Sig) × Prop) → Prop → List Bytes → Prop
  | .ret r, keyed, log => r.2 → keyed ∧ r.1.1 ∉ log
  | .draw _ k, keyed, log => ∀ b, Tells (k b) keyed log
  | .ask (.inr .key) k, keyed, log => ∀ r : Option Public, Tells (k r) (keyed ∨ r ≠ none) log
  | .ask (.inr (.complete l)) k, keyed, log => ∀ r, Tells (k r) keyed (l.msg :: log)
  | .ask _ k, keyed, log => ∀ r, Tells (k r) keyed log
end Vault
/-- Frazil's theorem for any such program. -/
def StepVault : Prop := ∀ (p : MoulinTables.Profile) (Q : ℕ) (c : MoulinTables.Code p ((Bytes × Sig) × Prop)) (h m : ℕ), p.Ok → Q ≤ 2 ^ 65 →
  (∀ H k, Keeps Q H k c {}) → Tells c False [] → Law.Calls Sum.isLeft c (h + 544 * m) → Law.Calls (!Sum.isLeft ·) c (32 * m) →
  Pr (flagged c) ≤ floor Q h m + smoothFactor ^ (3 * Q) * Real.exp (Q * Row.three.loss) *
    (World.rom.nma65 true (toNma (MoulinTables.bare p) (Prod.fst <$> c)) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512) ^ (1 - 1 / 256 : ℝ)

variable {p : Profile} (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ)
/-- The adversary with its book and the adapter, and the flag of the game. -/
def adapted (A : Adversary p (Bytes × Sig)) : MoulinTables.Code p.helpers ((Bytes × Sig) × Prop) :=
  (fun r => (r.1.1, r.1.2.key ≠ none ∧ r.1.1.1 ∉ r.1.2.signed)) <$> (around C Cs Q A).serve adapt {}
/-- The adapter on Frazil's vault is the vault here, until `H₊` is called on seeds that have not shown. -/
def StepAdapt : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  Bounded C Cs → A.Calls h m → Pr (game C Cs Q A) ≤ m * bits 256 + Pr (flagged (adapted C Cs Q A))
/-- The rules of Frazil's vault hold. -/
def StepKeeps : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (A : Adversary p (Bytes × Sig)) H k,
  Bounded C Cs → Keeps Q H k (adapted C Cs Q A) {}
def StepTells : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (A : Adversary p (Bytes × Sig)), Tells (adapted C Cs Q A) False []
def StepCounts : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ), A.Calls h m →
  Law.Calls Sum.isLeft (adapted C Cs Q A) (h + 34 * m) ∧ Law.Calls (!Sum.isLeft ·) (adapted C Cs Q A) (2 * m)

end OutsideTables
