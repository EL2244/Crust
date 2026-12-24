import OutsideTables.Statement.Engine.Translator
import OutsideTables.Statement.Sampled

/-! # Frazil for outside signers, on the engine, with the chains and the masked values of key generation

The game of `Engine/Game`, where a maker draws its noise by a sampler and the adversary first gets the masked values of key generation, and none of its other
replies. The limits in `Engine/Translator` and in `Sampled` stay, but for exact noise and the join with the engine. -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
open MoulinCores (bits)
open MoulinTables (Shares ChainsFit KeyShown maskedKey feigning exactNoise drawn devs roundings factors floor)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (sampler : Shares → PMF Pair) (Cs : Finset p.Holder) (cap : ℕ)
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
/-- `turn`, where a maker draws its noise by the sampler. -/
def turnWith (key : Key) (υ : F.Dg → F.Rounds) : (x : F.Turn C C' Z) → F.Home → Code F Q A (x.Reply β B × F.Home)
  | .hand a n ν, s => (s.runs a n).elim (pure (none, s)) fun r => if (a, n) ∈ s.done then pure (none, s) else do
      (← port (E.result a n)).elim (pure (none, s)) fun out => do
        let b := F.number r.1; let x := r.2.toOrder; let ν := s.desk.naming b (parts ν)
        let W : Desk F.R := { s.desk with
          book := (List.range x.attempts).foldl (fun B i => counted cap B (nameOf b i)) s.desk.book, named := update s.desk.named b (some ν) }
        if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
          let k := (truth key {} (← look .locks) 0).fill C'.1 0 (fun l => { toKeyPart := W.key l }) a
          let m := { learn fun s o => ((out.held s o).map (·.point)).getD 0 with toKeyPart := k.toKeyPart }
          (fun u => (some u, { s with desk := { W with handed := insert (a, b) W.handed }, done := insert (a, n) s.done })) <$>
            hand C Cs m ν key.1.2 a (fun n => sampler (m.shares (ν.slot n) n a)) b x
        else pure (none, { s with desk := W })
  | x, s => turn Cs cap E key υ x s
/-- `play` with the sampler and the masked values. -/
def playShown (P : KeyShown → F.Player C C' Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → F.Rounds))
  let ((msg, σ), s) ← (P w).serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnWith sampler Cs cap E key υ x s) {}
  pure (s.clash ∨ (← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
/-- The chance of a win with all batches, hand-offs and steps of signing on messages. -/
def onMessagesShown (X : F.Rules C C') (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)) : ℝ :=
  (real X.profile).Pr (playShown sampler Cs cap (F.mailPorts C C') P)
end Frame
open Frame

/-- **The engine, the key, the chains and the messages.** With exact noise, an adversary that ignores the masked values wins as often as in `onMessages`. With noise
from chains, the bound is the engine's error and the term for names plus that of `Wire.JoinedNumbers` at the translated adversary. -/
def JoinedOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C') (cap : ℕ),
  (∀ P, onMessagesShown (exactNoise 17 p.dev · 0) Cs cap X (fun _ => P) = onMessages Cs cap X P) ∧
  ∀ (d : MoulinTables.Chains) (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)) (k h g h' m u b : ℕ) (ε ε' a : ℝ), Joined Cs X k ε ε' → ChainsFit d → p.dev = devs 17 d →
    cap ≤ 2 ^ 65 → (∀ w, MailCalls (P w) h g h' m u b) →
    let m₁ := m + (4 * p.most + 1) * b; let h₂ := h + 34 * m₁; let m₂ := 3 * m₁ + p.most * u
    let A := Wire.moving (roundings 17) (feigning fun w => Frame.translate X (through X (P w)))
    A.Calls h g m₁ u ∧ onMessagesShown (drawn 17 d) Cs cap X P ≤ F.error k (h' + b) m + (h' + b : ℕ) ^ 2 / Fintype.card F.Dg +
      factors p.M * (layer p cap g u ε ε' + m₂ * bits 256 + floor cap h₂ m₂ +
        2 ^ (0.19 + a / 256) * max (endTerm C Cs cap (Wire.translate C C'.1 Cs cap A) h₂ m₂) (bits a))

end OutsideTables.Run
