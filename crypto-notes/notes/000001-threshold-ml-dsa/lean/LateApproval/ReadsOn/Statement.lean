import LateApproval.Statement.Engine
import Fips204.ReadsOn.Statement
/-! # Frazil after a late approval where SampleInBall reads on

The bounds hold for every game on the real engine that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace LateApproval.ReadsOn
open Common Common.KeyOnly Classical SeedEngine SeedEngine.Setting _root_.ReadsOn
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame Three Three.Run
open MoulinTables.Wire (Table)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The code of `Three.Run.play` around the real engine, with exact noise and the calls of H left open. -/
def body (N : ℕ) (ν : Notion) (P : Run.Late F C C' (Bytes × Sig)) : Prog ((F.setting C C').Call ⊕ Bytes) (Two (Call.Ans _) fun _ => Out) Prop := aside Table.law do
  let key ← sample (ideal Stock.key); let _ ← sample (pure ()); let υ ← sample (unif (F.Dg → F.Rounds))
  let (((msg, σ), G), t) ← played (exactNoise 17 p.dev · 0) N (F.mailPorts C C') key υ (Run.door.gated P)
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ t.desk.book.key ≠ none ∧ ¬ Excused C t.desk.book G msg ν)
/-- The step. The game makes at most 544 calls of H for a move that passes the gate, and four to verify. -/
def Step : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ) (ν : Notion)
  (P : Run.Late F C C' (Bytes × Sig)) (h h' h'' m b : ℕ), MailCalls (Run.door.shut P) h h' h'' m b →
  Run.play (exactNoise 17 p.dev · 0) N (F.mailPorts C C') (fun _ => pure ()) ν (fun _ => P) = aside (fun _ => unif Out) (body N ν P) ∧
    WithinHosted (real X.profile) alone (body N ν P) (Run.onMessages N X ν P + (h + 544 * m + 4 : ℕ) / 2 ^ 425)
/-- The bounds of `Three.Run.Unforgeable`. -/
def Lead : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ) (ν : Notion)
  (P : Run.Late F C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε : ℝ), Joined X k ε → N ≤ 2 ^ 65 → ν ≠ .released → MailCalls (Run.door.shut P) h h' h'' m b →
  let m' := m + 6 * F.most * b; let A := Wire.translate C C'.1 N (translate X (through X (Run.door.shut P)))
  let e := F.error k h'' m + 2 * (h' + m') * ε; let x := World.rom.nma65 true (Three.forger C C'.1 N (33 * m') A)
  WithinHosted (real X.profile) alone (body N ν P) (e + bound .three N (h + 544 * m') (33 * m') x + (h + 544 * m + 4 : ℕ) / 2 ^ 425) ∧
    ∀ a, WithinHosted (real X.profile) alone (body N ν P) (e + numbers .three N (h + 544 * m') (33 * m') a x + (h + 544 * m + 4 : ℕ) / 2 ^ 425)
end LateApproval.ReadsOn
