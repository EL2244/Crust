import Graupel.Turns.Request.Statement.Claim
import Graupel.Statement.Delivery.Claim
import Graupel.Witness.Delivery.Spec
import Graupel.Witness.Strong.Spec
/-! # Graupel with the response on request: witnesses and controls

The statements show that the game can be played and won, that an honest run gives a signature, and that the relay needs
two conditions of the claims: the count at the locks, and a goal that does not read the held part. Some statements ask
that all blocks pass. An evaluator that is no program meets this and is right but for chance 2 ^ (-990)
(Graupel.Luck.Every.everyBlock).

No control shows that a rule on dropping is needed for the bounds, and none is, by the claim Relays and AnyStore below.
These rules are meant to bound a party's memory, and the time in which a signature can still come out. No claim covers
either. The honest coordinator below asks for each share. No claim covers a coordinator that asks only when the summed lock lies near its grid, or the bytes that this test saves. -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

/-! ## The game can be won, and an honest run signs -/
/-- A forger with unbounded time wins with four calls of the hash and no message of Graupel, also in the one-more and
strong games. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) msg, #C < T →
  let A := atOnce F T N fun y => breaker F T N y.1.pk msg
  let A₁ := atOnce F T N fun y => repeated F T N 1 y.1.pk msg; let A₂ := atOnce F T N fun y => doubled F T N y.1.pk msg
  (Bounded F T N A 4 0 ∧ ∀ moment, forge F T N moment C A = 1) ∧
  (Bounded F T N A₁ 4 0 ∧ forgeMore F T N C A₁ = 1) ∧ Bounded F T N A₂ 4 0 ∧ forgeStrong F T N C A₂ = 1
/-- The chance that Graupel's honest coordinator, asking for each share at once, gets a valid signature. -/
def delivery (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) : ℝ :=
  success F T N (delivered F T N msg) C (atOnce F T N fun y => firstRounds F T N y.1.pk t I msg >>= lastRound F T N y.1.pk t)
/-- It is the chance in Graupel, so the bounds on delivery hold here. For some evaluator that is right but for chance
2 ^ (-990) and is no program, and for a PRF that is chosen by averaging and is not secure, it is 1 / 50,000 or more. -/
def Delivers : Prop := (∀ (E : Evaluator) (F : Primitives E) T N C t I msg,
    delivery F T N C t I msg = Live.delivery F T N C t I msg) ∧
  ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ ∀ hash T N C t I msg, #C < T → T ≤ #t.signers → N ≤ 128 →
    (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) →
    ∃ prf, 1 / 50000 ≤ delivery (E := E) ⟨hash, prf⟩ T N C t I msg

/-! ## The counts decide -/
/-- The adversary that never asks for a share and never gives an order. It reads the locks with 0 in place of each share
of z. -/
def silent (A : Threshold.Adversary (Graupel.scheme F T N) α) : Player F T N α :=
  Rule.Recall.atOnce (W := rule F T N) ⟨fun _ _ _ => [], fun y _ => read y⟩ |>.run A
/-- Let all blocks pass. The forger's signature does not count once all signers have opened, and it counts if one has not. -/
def CountsOpened : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  let A (l : Finset Party) := silent F T N fun y => do
    let _ ← requested F T N y.1.pk t I msg l.toList; breaker F T N y.1.pk msg
  forge F T N .opened C (A t.signers) = 0 ∧ ∀ j ∈ t.signers, forge F T N .opened C (A (t.signers.erase j)) = 1
/-- Let all blocks pass, and let no share be asked for. The forger's signature counts if one signer was not asked for its
locks. If all were, it counts only when no attempt had a good challenge, although no share of z has left. -/
def CountsLocks : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  (∀ j ∈ t.signers, forge F T N .answered C (silent F T N fun y => do
    let _ ← stopped F T N lie y.1.pk t I msg (t.signers.erase j); breaker F T N y.1.pk msg) = 1) ∧
  success F T N (fun r g => (· ∧ ∃ a, (r.1 a).isSome) <$> goal F T N .answered r.2 g) C (silent F T N fun y => do
    let c ← stopped F T N lie y.1.pk t I msg t.signers; (c, ·) <$> breaker F T N y.1.pk msg) = 0
/-- A later count. Party c sent its locks on the request to sign r, and it also sent its share of z for one of these
attempts. The attempt may differ between signers, so the count does not say that a signature can be formed. -/
def Responded (w : Log (scheme F T N)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (c : Party)
    (r : Request types) : Prop := Locked F T N w y c r ∧ ∃ run rid I a z, r.aux = .inr (rid, I) ∧ (y.2.2 a).isSome ∧
  .step c run (.inr (.inr (.response rid a))) (.response z) [] ∈ w.events
/-- The later count can be met. An adversary that asks at once has the same chance under it as under the count at the
locks. If all blocks pass, the forger that asks at once after a full round wins with chance below 1. -/
def MetAtOnce : Prop := (∀ (E : Evaluator) (F : Primitives E) T N C A,
    forgeAt F T N (Responded F T N) C (atOnce F T N A) = forge F T N .answered C (atOnce F T N A)) ∧
  Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
    forgeAt F T N (Responded F T N) C (atOnce F T N fun y => do
      let _ ← stopped F T N lie y.1.pk t I msg t.signers; breaker F T N y.1.pk msg) < 1
/-- Control: this relay does not serve the later count. If it asks for no share, the same forger wins for sure, while its
relay has a lower chance in Graupel's game. This is no attack, and a bound at the request for a share is open here. -/
def NotAtRequest : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  let A := silent F T N fun y => do let _ ← stopped F T N lie y.1.pk t I msg t.signers; breaker F T N y.1.pk msg
  forgeAt F T N (Responded F T N) C A = 1 ∧ Graupel.forge F T N .answered C (relay F T N A) < 1

/-! ## The premise Blind -/
/-- It holds for each scheme and rule under adaptive corruption, for the notions of the common game at each level. -/
def BlindMet : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (W : Rule S) f level,
  let M : Model S := .adaptive f
  W.Blind M (M.unapproved level) ∧ W.Blind M (M.unanswered level) ∧ W.Blind M (M.unreleased level)
/-- Graupel's model and goals meet it for each other store, each set of new inputs and each way to keep and to serve. So
Relays gives the same bounds for all of them, and the bounds do not test the rules on keeping and dropping. -/
def AnyStore : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (Store Ask : Type) empty keep serve,
  let W : Rule (Graupel.scheme F T N) := ⟨Store, Ask, Sent, empty, sent, keep, serve, read⟩; let M := Graupel.model F T N
  (∀ moment, W.Blind M (goal F T N moment)) ∧ W.Blind M (M.oneMore (answered F T N)) ∧
  W.Blind M fun y g => do pure ((← unmarked F T N y.1 g) ∨ (← twice F T N y g))
namespace Toy
abbrev types : Types := { Id := Unit, Card := Unit, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
/-- One party, which sends the bit 1 at each step. -/
def whole : Scheme types Empty fun _ => Unit where
  In := Unit; Out := Bool; State := Unit
  setup := pure ((), fun _ => (), ())
  card _ _ := ()
  coins := pure ()
  step _ _ _ _ _ := pure ((true, []), ())
  ideal _ _ x := x.elim
  verify _ _ _ _ := pure True
/-- The whole bit is held back, and the log reads 0 in its place. -/
def rule : Rule whole := ⟨Unit, Empty, Unit, (), fun _ => (), fun _ _ _ _ => (), fun a => a.elim, fun _ => false⟩
/-- The log holds the bit 0. -/
def zero : Goal whole Unit := fun _ g => pure (∃ i run x n, .step i run x false n ∈ g.log.events)
/-- Control: this goal reads the held part. One message reaches it on request, and no adversary reaches it in the whole
scheme. -/
def Reads : Prop := let M : Model whole := { tolerates _ _ := True }
  (∃ A, (rule.model M).adv .closed ∅ (rule.goal zero) A = 1) ∧ ∀ A, M.adv .closed ∅ zero A = 0
variable {X Y : Type} [Nonempty X] (f : X → Y) (D : PMF X)
/-- One party with a secret x, which sends f x at each step. -/
def image : Scheme types Empty fun _ => Unit := { whole with
  Out := Y, State := X
  setup := (fun x => ((), fun _ => x, ())) <$> sample D
  step _ _ _ _ x := pure ((f x, []), x) }
/-- The rule sends a preimage under f, and the log reads its image. -/
def inverting : Rule (image f D) := ⟨Unit, Empty, X, (), invFun f, fun _ _ _ _ => (), fun a => a.elim, f⟩
/-- Control: Relays does not count the work of a rule. For each injective f, the goal to name the secret meets Blind, so
Relays applies, and the party on request sends its secret in the clear. If f is one-way, the relay is no cheap program. -/
def Inverts : Prop := ∀ (X Y : Type) [Nonempty X] (f : X → Y) (D : PMF X), Injective f →
  (inverting f D).Blind { tolerates _ _ := True } (fun a g => pure (a = g.state ())) ∧
  ∀ run x s, (inverting f D).scheme.step () run (.inr (.inl x)) () (s, ()) = pure ((s, []), s, ())
end Toy
end Graupel.OnRequest
