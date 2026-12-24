import OutsideTables.Statement.Engine.Translator
import Fips204.ReadsOn.Statement
/-! # Frazil for outside signers where SampleInBall reads on

The bounds hold for every game on the real engine that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace OutsideTables.ReadsOn
open Common Common.KeyOnly Classical SeedEngine SeedEngine.Setting _root_.ReadsOn Wire Run Run.Frame
open MoulinCores (bits smoothFactor)
open MoulinTables (Row floor)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h}

/-- The code of `Frame.play` around the real engine, with the calls of H left open. -/
def body (Cs : Finset p.Holder) (cap : ℕ) (P : F.MailPlayer C C' (Bytes × Sig)) :
    Prog ((F.setting C C').Call ⊕ Bytes) (Two (Call.Ans _) fun _ => Out) Prop := aside Table.law do
  let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds))
  let ((msg, σ), s) ← P.serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn Cs cap (F.mailPorts C C') key υ x s) {}
  pure (s.clash ∨ (← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
/-- The step. The game makes at most 34 calls of H for a move, and four to verify. -/
def Step : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C')
  (cap : ℕ) (P : F.MailPlayer C C' (Bytes × Sig)) (h g h' m u b : ℕ), MailCalls P h g h' m u b →
  Frame.play Cs cap (F.mailPorts C C') P = aside (fun _ => unif Out) (body Cs cap P) ∧
    WithinHosted (real X.profile) alone (body Cs cap P) (onMessages Cs cap X P + (h + 34 * m + 4 : ℕ) / 2 ^ 425)
/-- The bounds of `Run.UnforgeableOnEngine`. -/
def Lead : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C')
  (cap : ℕ) (P : F.MailPlayer C C' (Bytes × Sig)) (k h g h' m u b : ℕ) (ε ε' a : ℝ), Joined Cs X k ε ε' → cap ≤ 2 ^ 65 → MailCalls P h g h' m u b →
  let m₁ := m + (4 * p.most + 1) * b; let h₂ := h + 34 * m₁; let m₂ := 3 * m₁ + p.most * u
  let y := endTerm C Cs cap (Wire.translate C C'.1 Cs cap (Frame.translate X (through X P))) h₂ m₂
  let added := F.error k (h' + b) m + (h' + b : ℕ) ^ 2 / Fintype.card F.Dg + layer p cap g u ε ε' + m₂ * bits 256 + floor cap h₂ m₂
  WithinHosted (real X.profile) alone (body Cs cap P)
      (added + smoothFactor ^ (3 * cap) * Real.exp (cap * Row.three.loss) * y ^ (1 - 1 / 256 : ℝ) + (h + 34 * m + 4 : ℕ) / 2 ^ 425) ∧
    WithinHosted (real X.profile) alone (body Cs cap P) (added + 2 ^ (0.19 + a / 256) * max y (bits a) + (h + 34 * m + 4 : ℕ) / 2 ^ 425)
end OutsideTables.ReadsOn
