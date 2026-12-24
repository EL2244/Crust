import LateApproval.Statement.Engine
import MoulinTables.Proof.Engine.Draws

/-! # The games with no gate and any test on the message, and what the parts of the proof give each other -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical

namespace Three
open MoulinTables
variable {p : Profile} (C C' : Finset p.Party) (Q : ℕ)
/-- The game of `MoulinTables.game`, where `E` excuses a message. -/
def but (E : Book p → Bytes → Prop) (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C C' Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ ¬ E B msg)
/-- The test reads who has sent on which view, and nothing else. -/
def Reads (E : Book p → Bytes → Prop) : Prop := ∀ B B' : Book p, B.called = B'.called → E B = E B'
/-- The bound for released messages. -/
def Core : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (but C C' Q Released A) ≤ bound .three Q h m (World.rom.nma65 true (forger C C' Q m A))
/-- The bound for messages that are signed late. -/
def CoreLate : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (but C C' Q (SignedLate C) A) ≤ bound .three Q h m (World.rom.nma65 true (forger C C' Q m A))

namespace Wire
open MoulinTables.Wire
variable {R : Rings p}
def but (E : Book p → Bytes → Prop) (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W, _) ← aside Table.law (Clerk.played C C' Q key A)
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ ¬ E W.book msg)
/-- `MoulinTables.Wire.Translates`, for each such test. -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (E : Book p → Bytes → Prop) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  Reads E → p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → A.Calls h h' m →
  Pr (but C C' Q E A) ≤ Pr (Three.but C C' Q E (translate C C' Q A)) + 2 * (h' + m) * ε
/-- The game with a sampler and the masked values. -/
def butShown (s : Shares → PMF Pair) (E : Book p → Bytes → Prop) (A : KeyShown → Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let ((msg, σ), W, _) ← aside Table.law ((A w).serve (σ := Desk R × Vault p) (fun
    | .inl z, t => (·, t) <$> call (R := Common.Two (fun _ => Out) Table.Val) (.inl z) | .inr x, t => moveWith s C C' Q key x t) ({}, {}))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ ¬ E W.book msg)
/-- The first part of `MoulinTables.Wire.Shown`, for each such test. -/
def Shown : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (E : Book p → Bytes → Prop) (s : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ)
  (A : KeyShown → Player R (Bytes × Sig)), Reads E → Under 17 p.dev s μ F →
  Pr (butShown C C' Q s E A) ≤ 1.0018 * F ^ (Q * p.N) * Pr (but C C' Q E (Wire.moving μ (feigning A)))
end Wire
end Three

namespace Three.Run
open SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Run MoulinTables.Run.Frame
open MoulinTables.Wire (Table)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β : Type} {A : Q → Type} {B : Z → Type}
/-- `Three.Run.play` with no gate. -/
def playBut (s : Shares → PMF Pair) (N : ℕ) (E : Ports F C C' Q A Z β B) {W : Type} (first : Key → PMF W) (T : Book p → Bytes → Prop)
    (P : W → F.Player C C' Z β B (Bytes × Sig)) : Prog Q A Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (first key); let υ ← sample (unif (F.Dg → F.Rounds))
    let ((msg, σ), t) ← played s N E key υ (P w)
    pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ t.desk.book.key ≠ none ∧ ¬ T t.desk.book msg)
/-- From the messages of the engine to ideal batches, with exact noise and with a sampler. -/
def ToBatches : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ) (T : Book p → Bytes → Prop)
  (k h h' h'' m b : ℕ) (ε : ℝ), Reads T → Joined X k ε →
  (∀ P : F.MailPlayer C C' (Bytes × Sig), MailCalls P h h' h'' m b →
    (real X.profile).Pr (playBut (exactNoise 17 p.dev · 0) N (F.mailPorts C C') (fun _ => pure ()) T fun _ => P) ≤
      F.error k h'' m + Pr (Three.Wire.but C C'.1 N T (translate X (through X P)))) ∧
  ∀ (s : Shares → PMF Pair) (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)), (∀ w, MailCalls (P w) h h' h'' m b) →
    (real X.profile).Pr (playBut s N (F.mailPorts C C') (fun key => maskedKey key.2) T P) ≤
      F.error k h'' m + Pr (Three.Wire.butShown C C'.1 N s T fun w => translate X (through X (P w)))
end Three.Run

namespace Two
open MoulinTables.Two
variable {p : Profile} (C C' : Finset p.Party) (Q : ℕ)
def but (E : Book p → Bytes → Prop) (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C C' Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ ¬ E B msg)
def Reads (E : Book p → Bytes → Prop) : Prop := ∀ B B' : Book p, B.called = B'.called → E B = E B'
def Core : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (but C C' Q Released A) ≤ bound p.row Q h m (World.rom.nma65 true (forger C C' Q m A))
def CoreLate : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (but C C' Q (SignedLate C) A) ≤ bound p.row Q h m (World.rom.nma65 true (forger C C' Q m A))
namespace Wire
open MoulinTables.Two.Wire
variable {R : Rings p}
def but (E : Book p → Bytes → Prop) (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W, _) ← aside Table.law (Clerk.played C C' Q key A)
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ ¬ E W.book msg)
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (E : Book p → Bytes → Prop) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  Reads E → p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → A.Calls h h' m →
  Pr (but C C' Q E A) ≤ Pr (Two.but C C' Q E (translate C C' Q A)) + 2 * (h' + m) * ε
end Wire
end Two

end LateApproval
