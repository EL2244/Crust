import MoulinUnaided.Statement.Composed
import Moulin.IdealSigner.Statement.Released
/-! # Unaided Moulin with late approval

A party may take part in rounds 1 to 3 of an attempt before its application approves the message, and asks for consent only
before round 4. The parties' programs are those of `Scheme`. Only the note of release moves: a party notes it in the step that
sends round 4, with the commitment hash of its pick as the mark. A message then counts as signed only if each honest signer
of one request sent round 4 for one and the same commitment hash (`unreleased`, at the highest level). The command `sign`
here starts the attempt, and the step of round 4 stands for the consent.

The reduction is that of `Reduction` and `Simulator`, which calls for a response only once all honest signers have sent
round 4 under one view. It ends at the game of `Moulin.IdealSigner.Released`, where late approval costs the factor 2.545 on the
solvers' advantage. Preprocessing and channels are ideal, corruption is static, and there is one key generation. A message
counts as signed from round 4 on, also if the hidden test rejects the attempt or a party got false replies before it sent
round 4. A request has one attempt, masks are Gaussian, and attempts that are never approved count toward the cap on
attempts. A second signature on a signed message is no forgery here. No witness here shows an honest run that
delivers a signature under these notes. -/
noncomputable section
namespace MoulinUnaided.Released
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)

/-! ## The scheme -/
/-- The scheme `S` with other notes, which `re` makes from the run, the input, the state before the step and the old notes. -/
@[reducible] def renote {O : Type} {R : O → Type} (S : Scheme τ O R)
    (re : ℕ → Command τ ⊕ S.In → S.State → List (Note τ) → List (Note τ)) : Scheme τ O R :=
  { S with step := fun i n x c m => (fun r => ((r.1.1, re n x m r.1.2), r.2)) <$> S.step i n x c m }
/-- The commitment hash of the pick, if the step on `x` in run `n` is the one that sends round 4. -/
def releases (n : ℕ) : Command τ ⊕ In → Machine → Option Bytes
  | .inr (.sum _), m => match m.runs n with
    | some (.online sid _ _ (some p) [.v _, .W _]) => (m.loaded sid).map fun _ => p.ct
    | _ => none
  | _, _ => none
/-- The release of round 1 is dropped, and that of round 4 is added. -/
def notes (n : ℕ) (x : Command τ ⊕ In) (m : Machine) (l : List (Note τ)) : List (Note τ) :=
  l.filter (fun y => !(y matches .release _)) ++ (releases n x m).toList.map (.release (τ := τ))
abbrev scheme (Q : Caps) : Scheme τ Oracle Oracle.Answer := renote (MoulinUnaided.scheme Q) notes
def model (Q : Caps) : Model (scheme Q) := capped _ Q
/-- The chance of a forgery on a message that is not released. -/
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ :=
  (model Q).adv (.random Oracle.law) C ((model Q).unreleased 4) A

/-! ## The core -/
/-- The message of each opened attempt, and the messages for which the core gave its last round. -/
structure Book where (opened : ℕ × Slot → Option Bytes) (answered : List Bytes)
def Book.note (B : Book) : (x : Core.Call) → x.Reply → Book
  | .commit sid a msg, some _ => { B with opened := update B.opened (sid, a) msg }
  | .respond sid a .., some _ => { B with answered := (B.opened (sid, a)).toList ++ B.answered }
  | _, _ => B
/-- The core's answers, with the book beside its state. -/
def answer (Q : Caps) (x : Core.Call) (σ : (Core.Public × Core.Secrets) × Book) :
    Prog Oracle Oracle.Answer (x.Reply × (Core.Public × Core.Secrets) × Book) :=
  (fun y => (y.1, y.2, σ.2.note x y.1)) <$> Core.answer Q x σ.1
/-- The game against the core, in which the answered messages stand in place of the signed ones. -/
def core (Q : Caps) : Game Unit Core.Call.Reply (Bytes × Sig) :=
  Game.on Oracle.law ((fun s => ((), (.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩)) <$> sample Stock.key) (answer Q)
    fun o σ => Core.wins o { σ.1.1 with signed := σ.2.answered }

/-! ## The reduction -/
/-- The scheme on zero values, with the same notes. -/
abbrev shadow (Q : Caps) : Scheme τ Core.Call Core.Call.Reply := renote (MoulinUnaided.shadow Q) notes
def toShadow (Q : Caps) : (x : Move (scheme Q)) → Prog (Move (shadow Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := shadow Q) (.oracle z))
  | .step i n x => call (Move.step (S := shadow Q) i n x)
  | .corrupt i => call (Move.corrupt (S := shadow Q) i)
  | .ideal c x => call (Move.ideal (S := shadow Q) c (.inl x))
variable (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))
/-- The caller of the core that the reduction makes of `A`. -/
def toCore : Core.Adversary := fun _ =>
  (fun r => (r.1.msg, r.1.sig)) <$> (capped (shadow Q) Q).play C fun x => (A x).via (toShadow Q)
/-- The caller of the ideal signer, by the simulator of the first claims. -/
def reduction : IdealSigner.Adversary := Core.simulator Q (toCore Q C A)

/-! ## The claims -/
/-- **The note is exact.** A step that notes a release calls one oracle, sends its message of round 4, closes the run and does nothing else. -/
def Exact : Prop := ∀ i n x m y, releases n x m = some y → ∃ (z : Oracle) (val : z.Answer → Val), ∃ sid t a msg σ v W D dw,
  m.step i n x = ora z >>= fun A => act (.send (Place.at ⟨sid, t, some (a, msg), [.sum σ, .v v, .W W, .loaded D dw]⟩) (val A)) >>=
    fun _ => (m.set n none).quiet
/-- **The scheme shows no more than the core.** -/
def ToCore : Prop := ∀ Q C A, Q.names = 1 → forgery Q C A ≤ (core Q).chance (toCore Q C A)
/-- **The core shows no more than the ideal signer**, but for `P^-3` for each value named in a check, each load and each attempt. -/
def Simulated : Prop := ∀ (Q : Caps) (A : Core.Adversary),
  (core Q).chance A ≤ (IdealSigner.Released.game Q.signer .message).chance (Core.simulator Q A) + Q.checks
/-- **A forger against the scheme wins against the ideal signer** in the game that counts released responses. -/
def Online : Prop := ∀ Q C A, Q.names = 1 →
  forgery Q C A ≤ (IdealSigner.Released.game Q.signer .message).chance (reduction Q C A) + Q.checks
/-- **The reduction** makes `n + 462 M` calls of the oracles and `96 M` other calls around an adversary with `n` and `M`. -/
def Counted : Prop := ∀ Q C A n M, (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M →
  (∀ i, Law.Calls IdealSigner.Call.isOracle (reduction Q C A i) (n + 462 * M)) ∧
    Sends IdealSigner.Call.isOracle (reduction Q C A) (96 * M)
/-- At most `2^60` attempts and `2^61` batches, an order up to `2^16`, and the adversary's calls and moves. -/
def Within (α : ℝ) (n M : ℕ) : Prop := Q.names = 1 ∧ IdealSigner.Range Q.signer α ∧
  (∀ i, Law.Calls Move.isOracle (A i) n) ∧ Sends Move.isOracle A M ∧ n + 558 * M ≤ 2 ^ 256
open IdealSigner.Released (late toLattices toForgery) in
/-- **A classical forger** gives solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, and also a key-only forger
with `t` in full or a finder of the key. The added terms are those of `MoulinUnaided.Secure`. -/
def Secure : Prop := ∀ Q C A α n M, Within Q A α n M →
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer (reduction Q C A))) + Q.extra n M ∧
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512)) + Q.extra n M
/-- The same, given the bound on the ideal signer, which `MoulinUnaided/Released/Main` puts in. -/
def Composes : Prop := IdealSigner.Released.Classical → Secure
end MoulinUnaided.Released
