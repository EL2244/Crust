import MoulinTables.Statement.Engine.Translator
import Fips204.ReadsOn.Statement
/-! # Frazil where SampleInBall reads on

The bounds hold for every game on the real engine that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace MoulinTables.ReadsOn
open Common Common.KeyOnly Classical SeedEngine SeedEngine.Setting _root_.ReadsOn Run Run.Frame
open Wire (Table)
open MoulinCores (bits smoothFactor)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The code of `Frame.play` around the real engine, with the calls of H left open. -/
def body (N : ℕ) (P : F.MailPlayer C C' (Bytes × Sig)) : Prog ((F.setting C C').Call ⊕ Bytes) (Two (Call.Ans _) fun _ => Out) Prop := aside Table.law do
  let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds))
  let ((msg, σ), s) ← P.serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N (F.mailPorts C C') key υ x s) {}
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
/-- The step. The game makes at most 544 calls of H for a move, and four to verify. -/
def Step : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : F.MailPlayer C C' (Bytes × Sig)) (h h' h'' m b : ℕ), MailCalls P h h' h'' m b →
  Frame.play N (F.mailPorts C C') P = aside (fun _ => unif Out) (body N P) ∧
    WithinHosted (real X.profile) alone (body N P) (onMessages N X P + (h + 544 * m + 4 : ℕ) / 2 ^ 425)
/-- The bounds of `Run.UnforgeableOnEngine`. -/
def Lead : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : F.MailPlayer C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε a : ℝ), Joined X k ε → N ≤ 2 ^ 65 → MailCalls P h h' h'' m b →
  let m' := m + 6 * F.most * b; let A := Wire.translate C C'.1 N (translate X (through X P))
  WithinHosted (real X.profile) alone (body N P) (F.error k h'' m + 2 * (h' + m') * ε + floor N (h + 544 * m') (33 * m') +
      smoothFactor ^ (3 * N) * Real.exp (N * Row.three.loss) * endTerm C C'.1 N A (h + 544 * m') (33 * m') ^ (1 - 1 / 256 : ℝ) +
      (h + 544 * m + 4 : ℕ) / 2 ^ 425) ∧
    WithinHosted (real X.profile) alone (body N P) (F.error k h'' m + 2 * (h' + m') * ε + floor N (h + 544 * m') (33 * m') +
      2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N A (h + 544 * m') (33 * m')) (bits a) + (h + 544 * m + 4 : ℕ) / 2 ^ 425)
end MoulinTables.ReadsOn
