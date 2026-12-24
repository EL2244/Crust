import MoulinUnaided.Statement.AdaptiveComposed
import Common.Threshold.Refused.Statement.Bearing
/-! # Unaided Moulin under adaptive corruption: only a key session that starts can lose the key

In the game of Statement/Adaptive, one command to reshare toward a committee with T corrupt parties, sent to an honest
party beside T - 1 corrupt ones, makes the key count as lost, also if no session follows. No forgery counts after it. Here
a command that leads to no session loses nothing. The key counts as lost only if the resource started a key generation or a resharing whose
receivers have T corrupt parties or more at the end. It starts a resharing only once each honest party of a set of T old
parties or more has agreed to it while it held the old share. The adversary makes that start
itself, before any honest message. So commands in the old role to holders that reach T with the corrupt parties (one beside
T - 1) still lose the key. Commands that cannot start a session stop counting, such as commands in the new role, with
another aux, to parties with no share, or over the caps. The scheme, the play, the moment at which a message counts
as signed, the reductions and the bounds are those of the claims as they stand. Only the claims below are restated. -/
noncomputable section
namespace MoulinUnaided.Adaptive.Refused
open Common Common.Threshold Moulin Finset Classical

/-- The receivers of each key session that the resource started have fewer than T corrupt parties. This reads the state of
the resource and not the log, so it has no reading on real channels. -/
def Held {Q : Caps} (g : Config (scheme Q)) : Prop :=
  ∀ sid x, g.shared.1.keyed sid = some x → #(x.c.parties.filter g.log.Corrupt) < x.c.T
/-- A valid signature under a key that an honest party generated, while Held holds, on a message that Adaptive.win counts
as new. -/
def win (Q : Caps) : Goal (scheme Q) (Forgery τ') := fun f g =>
  (model Q).bearing.forged 4 (fun w f => Held g ∧ (model Q).New w (Sent w) false 4 f) f g
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ')) : ℝ :=
  (model Q).adv (.random IdealSigner.Oracle.law) C (win Q) A
/-- Adaptive.ToCore and Adaptive.Signing for this chance, which is at least the chance in the game as it stands. -/
def Signing : Prop := ∀ Q C A, Adaptive.forgery Q C A ≤ forgery Q C A ∧ forgery Q C A ≤ (Core.game Q).chance (toCore Q C A) ∧
  forgery Q C A ≤ (IdealSigner.game Q.signer .message).chance (Core.simulator Q (toCore Q C A)) + Q.checks
/-- Adaptive.Secure for this chance. -/
def Secure : Prop := ∀ Q C A α n M, IdealSigner.Range Q.signer α → (∀ i, Law.Calls Move.isOracle (A i) n) →
  Sends Move.isOracle A M → n + 558 * M ≤ 2 ^ 256 →
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer (reduction Q C A)) + Q.extra n M ∧
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512) + Q.extra n M
/-- What is gained, on one move at a fixed table: a command in the new role to an honest member, toward a committee with no
party and threshold 0, ends protection in the game as it stands if the member and the corrupt members reach T. It keeps
Held, and it lets no key session start that could not start before. No control shows that Held is needed. -/
def Gains : Prop := ∀ Q (table : (z : IdealSigner.Oracle) → z.Answer) (g : Config (scheme Q)) i run (h : Holding τ') l sid old S
  (B : Finset ℕ), ¬ g.log.Corrupt i → (∀ t, ¬ g.log.Started i run t) → (∀ j ∈ B, g.log.Corrupt j) →
  insert i B ⊆ h.com.parties → h.com.T ≤ #(insert i B) →
  ∀ r ∈ (fixed table ((model Q).answer (.step i run (.inl (.reshare h ⟨0, ∅, l⟩ (.reshare sid old S true)))) g)).support,
    ¬ (model Q).Protects r.2.log true h ∧ (Held g → Held r.2) ∧
      ∀ u, r.2.shared.1.KeyStarts g.log.Corrupt Q u ↔ g.shared.1.KeyStarts g.log.Corrupt Q u
end MoulinUnaided.Adaptive.Refused
