import MoulinCores.Statement.Engine.Joined
import Fips204.ReadsOn.Statement
/-! # Serac where SampleInBall reads on

The bounds hold for every game on the real engine that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace MoulinCores.ReadsOn
open Common Common.KeyOnly SeedEngine SeedEngine.Setting _root_.ReadsOn Wire Run Run.Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The code of `Frame.playShown` around the real engine, with the calls of H left open. -/
def body (ν : Vec 5 Short → PMF Pair) (N : Counts) (P : Opened → F.MailPlayer C C' (Bytes × Sig)) :
    Prog ((F.setting C C').Call ⊕ Bytes) (Two (Call.Ans _) fun _ => Out) Prop := aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let ((msg, σ), s) ← (P w).serve (σ := F.Home C C') (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnWith ν N (F.mailPorts C C') key x s) {}
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
/-- The step, for each sampler. The game makes at most four calls of H for a move, and four to verify. -/
def Step : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (ν : Vec 5 Short → PMF Pair)
  (P : Opened → F.MailPlayer C C' (Bytes × Sig)) (h h' h'' m : ℕ), (∀ w, MailCalls (P w) h h' h'' m) →
  playShown ν N (F.mailPorts C C') P = aside (fun _ => unif Out) (body ν N P) ∧
    WithinHosted (real X.profile) alone (body ν N P) (onMessagesShown ν N X P + (h + 4 * m + 4 : ℕ) / 2 ^ 425)
/-- The bounds of `Run.JoinedOnEngine`. -/
def Lead : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (d : Chains) (P : Opened → F.MailPlayer C C' (Bytes × Sig)) (h h' h'' m : ℕ) (a : ℝ), d.Serve p N → (∀ w, MailCalls (P w) h h' h'' m) →
    let m' := F.perMove * m; let y := endTerm C N (joinedAdversary N X P) (h + 4 * m + 4 * m') (2 * m')
    (∀ (k b : ℕ) (ε : ℝ), Joined X k → F.rings.Ok ε → (∀ w, Names (P w) b) → WithinHosted (real X.profile) alone (body d.draw N P)
      (bound X.profile { hashes := h'', steps := m, salts := m, tests := m, names := b } k 1 + joinedBound p N a ((h' + m') * ε) y +
        (h + 4 * m + 4 : ℕ) / 2 ^ 425)) ∧
    ∀ l, Joined X (Common.q ^ 11) → (F.setting C C').Sized l → l = 256 ∨ l = 260 → 2 ^ 256 ≤ residues F.short.check.Λ →
      2 ^ 256 ≤ residues F.long.check.Λ → F.rings.Ok (bits 252) → (∀ w, Names (P w) (2 ^ 62)) → Capped X h'' m → h' + m' ≤ 2 ^ 128 →
      WithinHosted (real X.profile) alone (body d.draw N P) (3 * bits 124 + joinedBound p N a (bits 124) y + (h + 4 * m + 4 : ℕ) / 2 ^ 425)
end MoulinCores.ReadsOn
