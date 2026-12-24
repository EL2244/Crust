import MoulinUnaided.Statement.Released
import Moulin.IdealSigner.Statement.Strong
/-! # Unaided Moulin: strong unforgeability

The scheme is that of `Statement/Released`, in which a party notes its release in the step that sends round 4, with the commitment hash
of its pick as the mark. The adversary wins with a valid signature whose commitment hash was not released for its message by each
honest signer of one request, or with two different valid signatures on one message that share this hash (`strong`, at the
highest level). By the pigeonhole principle, which is not stated here, it cannot hold more signatures on a message than attempts reached
round 4 for it. An attempt counts from round 4 on, also if the hidden test rejects it. No check stops a false commitment before round 4,
so the coordinator can choose the hash that an attempt excuses, and the claim gives little more than this count. A hash is excused also
where the honest signers sent round 4 toward it under different views. Signatures are decoded, so two encodings of one signature count as one.

The reduction is that of `Reduction` and `Simulator`, and hands on the second signature. It ends at the game of
`Moulin.IdealSigner.Strong`. Preprocessing and channels are ideal, corruption is static, and there is one key generation.
The ending at the stock signer and the step to bytes are not stated. The advantage against MSIS stands inside the factor and the power. -/
noncomputable section
namespace MoulinUnaided.Strong
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)

/-! ## The scheme -/
/-- The mark of a signature is its commitment hash. -/
def marking {O : Type} {R : O → Type} (S : Scheme τ O R) : Marking S := { mark := fun _ _ _ σ => pure σ.ct }
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (Released.scheme Q) (Forgery τ × Sig)) : ℝ :=
  (Released.model Q).adv (.random Oracle.law) C ((Released.model Q).strong (marking _) 4) A

/-! ## The core -/
/-- The message and commitment hash of each tested attempt, and those for which the core gave its last round. -/
structure Book where (marked : ℕ × Slot → Option (Bytes × Bytes)) (answered : List (Bytes × Bytes))
/-- The message and commitment hash that a test picks on the returned value. -/
def mark (p : Core.Public) : Core.Call → Prog Oracle Oracle.Answer (Option (Bytes × Bytes))
  | .test sid a W => match p.batch sid, p.tries sid a with
    | some (_, _, pub, _), .opened msg => Option.map (msg, ·.ct) <$> Core.pickOn call (p.key.getD default) msg (unpack W + pub a)
    | _, _ => pure none
  | _ => pure none
def Book.note (B : Book) (e : Option (Bytes × Bytes)) : (x : Core.Call) → x.Reply → Book
  | .test sid a _, some _ => { B with marked := update B.marked (sid, a) e }
  | .respond sid a .., some _ => { B with answered := (B.marked (sid, a)).toList ++ B.answered }
  | _, _ => B
def answer (Q : Caps) (x : Core.Call) (σ : (Core.Public × Core.Secrets) × Book) :
    Prog Oracle Oracle.Answer (x.Reply × (Core.Public × Core.Secrets) × Book) := do
  let e ← mark σ.1.1 x; let y ← Core.answer Q x σ.1
  pure (y.1, y.2, σ.2.note e x y.1)
/-- The first signature is valid, and its mark was not answered or a second valid signature shares it. -/
def wins (o : (Bytes × Sig) × Sig) (key : Option Key) (answered : List (Bytes × Bytes)) : Prog Oracle Oracle.Answer Bool :=
  key.elim (pure false) fun key => do
    let pk : PK := ⟨key.1, ← call (Oracle.expandA key.1), key.2⟩
    let ok ← accepts (call <| Oracle.hash ·) 55 pk o.1.1 o.1.2; let ok' ← accepts (call <| Oracle.hash ·) 55 pk o.1.1 o.2
    pure (decide (ok ∧ ((o.1.1, o.1.2.ct) ∉ answered ∨ ok' ∧ o.2.ct = o.1.2.ct ∧ o.2 ≠ o.1.2)))
def core (Q : Caps) : Game Unit Core.Call.Reply ((Bytes × Sig) × Sig) :=
  Game.on Oracle.law ((fun s => ((), (.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩)) <$> sample Stock.key) (answer Q)
    fun o σ => wins o σ.1.1.key σ.2.answered
abbrev Caller := Unit → Prog Core.Call Core.Call.Reply ((Bytes × Sig) × Sig)

/-! ## The reduction -/
/-- The simulator of `Statement/Simulator`, which hands on both signatures. -/
def simulator (Q : Caps) (A : Caller) : IdealSigner.Strong.Adversary := fun _ =>
  (fun r => (⟨some r.1.1, r.2.2.guesses⟩, r.1.2)) <$> (A ()).serve (Core.simulate Q)
    (.init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
variable (Q : Caps) (C : Finset ℕ) (A : Adversary (Released.scheme Q) (Forgery τ × Sig))
def toCore : Caller := fun _ =>
  (fun r => ((r.1.1.msg, r.1.1.sig), r.1.2)) <$> (capped (Released.shadow Q) Q).play C fun x => (A x).via (Released.toShadow Q)
def reduction : IdealSigner.Strong.Adversary := simulator Q (toCore Q C A)

/-! ## The claims -/
/-- **The scheme shows no more than the core.** -/
def ToCore : Prop := ∀ Q C A, Q.names = 1 → forgery Q C A ≤ (core Q).chance (toCore Q C A)
/-- **The core shows no more than the ideal signer**, but for `P^-3` for each value named in a check, each load and each attempt. -/
def Simulated : Prop := ∀ (Q : Caps) (A : Caller),
  (core Q).chance A ≤ (IdealSigner.Strong.game Q.signer .message).chance (simulator Q A) + Q.checks
/-- **A strong forger against the scheme wins the strong game against the ideal signer.** -/
def Online : Prop := ∀ Q C A, Q.names = 1 →
  forgery Q C A ≤ (IdealSigner.Strong.game Q.signer .message).chance (reduction Q C A) + Q.checks
/-- **The reduction** makes `n + 462 M` calls of the oracles and `96 M` other calls around an adversary with `n` and `M`. -/
def Counted : Prop := ∀ Q C A n M, (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M →
  (∀ i, Law.Calls IdealSigner.Call.isOracle (reduction Q C A i) (n + 462 * M)) ∧
    Sends IdealSigner.Call.isOracle (reduction Q C A) (96 * M)
/-- At most `2^60` attempts and `2^61` batches, an order up to `2^16`, and the adversary's calls and moves. The terms for checks are near
`2^-69` at `2^61` batches, and the bound says nothing from `2^45` resharings on. -/
def Within (α : ℝ) (n M : ℕ) : Prop := Q.names = 1 ∧ IdealSigner.Range Q.signer α ∧
  (∀ i, Law.Calls Move.isOracle (A i) n) ∧ Sends Move.isOracle A M ∧ n + 558 * M ≤ 2 ^ 256
open IdealSigner.Released (late) in
open IdealSigner.Strong (toLattices toForgery) in
/-- **A classical strong forger** gives solvers for MLWE, SelfTargetMSIS and MSIS at the parameters of ML-DSA-65, and also a key-only
forger with `t` in full, a finder of the key or a solver for MSIS. The added terms are those of `MoulinUnaided.Secure`. -/
def Secure : Prop := ∀ Q C A α n M, Within Q A α n M →
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer (reduction Q C A))) + Q.extra n M ∧
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512)) + Q.extra n M
/-- The same, given the bound on the ideal signer. -/
def Composes : Prop := IdealSigner.Strong.Classical → Secure
/-- The game covers the one with late approval: a forgery on an unreleased message wins here too. -/
def Stronger : Prop := ∀ Q C A, Released.forgery Q C A ≤ forgery Q C fun x => (fun f => (f, f.sig)) <$> A x
end MoulinUnaided.Strong
