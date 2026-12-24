import MoulinTables.Statement.Two.Engine.Translator
import MoulinTables.Statement.Two.Wire.Sampled

/-! # Frazil on the engine in two rounds, with the chains and the masked values of key generation

The game of `Two/Engine/Game`, where a party draws its noise by a sampler and the adversary first gets the masked values of key generation (`maskedKey`), and
none of its other replies. The bytes of the sampler are uniform and unseen, and the forger still draws exactly. The program of key generation is
left out. The limits in `Two/Engine/Translator`, `Sampled` and `Two/Wire/Sampled` stay, but for exact noise and the join with the engine. -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
open MoulinCores (bits)
/-- The shares `a_j` of party `j` at all places. -/
def Mine.shares {p : Profile} {R : Rings p} (m : Mine R) (j : p.Party) (a : Name) : Shares := let s := m.slot a
  (fun i => some (R.pr₁ (R.pts₁.weight (R.slot₁ s) (p.wide a i) j * p.row.k₁ * m.x₁ a i)).val,
    fun i => some (R.pr₂ (R.pts₂.weight (R.slot₂ s) (p.narrow a i) j * p.row.k₂ * m.x₂ a i)).val)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (ν : Shares → PMF Pair) (N : ℕ)
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
/-- `turn`, where a party draws its noise by `ν`. -/
def turnWith (key : Key) (υ : F.Dg → F.Rounds) : (x : F.Turn C C' Z) → F.Home → Code F Q A (x.Reply β B × F.Home)
  | .commit j a, s => let B := s.desk.book
    if s.desk.Waits j a ∧ (a ∈ B.committed ∨ B.tries < N) then do
      let B := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
      let m := s.mine j
      let y ← sample (ν (m.shares j a)); let t ← aside' a; let u ← m.send C j [] t key.1.2 y (.commit a)
      pure (some ⟨.commit a, u⟩, { s with
        desk := { s.desk with book := B, committed := insert (j, a) s.desk.committed }
        mine := update s.mine j { m with keys := update m.keys a (m.bunch C j t a) } })
    else pure (none, s)
  | x, s => turn N E key υ x s
/-- `play` with the sampler and the masked values. -/
def playShown (P : KeyShown → F.Player C C' Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → F.Rounds))
  let ((msg, σ), s) ← (P w).serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnWith ν N E key υ x s) {}
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
/-- The chance of a forgery with all batches, Commit and all steps after the message on messages. -/
def onMessagesShown (X : F.Rules C C') (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)) : ℝ :=
  (real X.profile).Pr (playShown ν N (F.mailPorts C C') P)
end Frame
open _root_.MoulinTables.Two.Run.Frame

/-- **The engine, the key, the chains and the messages.** With exact noise, an adversary that ignores the masked values wins as often as in `onMessages`.
With noise from chains, the bound is the engine's error plus that of `Two.Wire.JoinedNumbers` at the translated adversary. -/
def JoinedOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ),
  (∀ P, onMessagesShown (exactNoise p.row.n p.dev · 0) N X (fun _ => P) = onMessages N X P) ∧
  ∀ (d : Chains) (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε a : ℝ), Joined X k ε → ChainsFit d →
    p.dev = devs p.row.n d → N ≤ 2 ^ 65 → (∀ w, MailCalls (P w) h h' h'' m b) →
    let m' := m + 4 * F.most * b; let A := Wire.moving (roundings p.row.n) (feigning fun w => translate X (through X (P w)))
    A.Calls h h' m' ∧ onMessagesShown (drawn p.row.n d) N X P ≤ F.error k h'' m + factors p.N * (2 * (h' + m') * ε +
      p.row.floor N (h + 1088 * m') (49 * m') +
      2 ^ (0.21 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (h + 1088 * m') (49 * m')) (bits a))

end MoulinTables.Two.Run
