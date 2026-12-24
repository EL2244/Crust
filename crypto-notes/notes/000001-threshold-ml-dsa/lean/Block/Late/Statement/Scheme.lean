import Block.Statement.Composed
/-! # Blocks with late approval, over ideal preprocessing, a trusted coin and ideal channels

A party may take part in rounds 1 to 3 of an attempt before its application approves the message, and asks for consent only before
round 4. The parties' programs are those of `Block.Statement.Scheme`. Only the note of release moves: a party notes it in the step that
sends round 4, with the commitment hash of its pick as the mark. A message then counts as signed only if each honest signer of one
request sent round 4 for one and the same commitment hash (`unreleased`, at the highest level).

The reduction is that of `Statement/Reduction` and `Statement/Simulator` there, which calls for a response only once all honest signers have sent
round 4 under one view. It ends at the kit's ideal signer, with a book of the messages on which a response was released. The claims hold for
each kit, and `Sets` puts in the bound for key sets 5 and 6.

What is ideal, what is more or less than the protocol gives and what is left out is listed in the headers of `Scheme` and `Prep` there.

*Limits.* No program has a gate for consent. The command `sign` only starts the attempt, and the step that sends round 4 stands for the consent. Rounds 1 to 3
show the rounded `w` of the attempt, the value `v` and a masked check value, and no response. Round 4 counts also if the hidden test rejects the attempt,
or if a party got false replies before it. Attempts that nobody approves count toward the cap of `2^60`. Only the game keeps this cap, and the
coordinator alone can spend it. A second signature on a signed message is no forgery. A forgery counts only under a protected key, as in
`Statement/Claims`: beside `T - 1` corrupt parties, one command to move the key to a committee that does not bear its corrupt parties makes the key count
as lost, also if the command is ignored. That each win with early notes is a win here is not stated.

*No late form.* The ideal board shows a sum only once each honest signer has sent under one view, which gives "each honest signer" and "one commitment
hash", and the ideal preprocessing refuses a block with fewer than `T` signers. The claims of `Block` on real messages, a tossed coin, quantum
calls and many keys, and those of `Block/Refused`, which drop the loss by commands, count a message as signed from round 1.
`Block/Sets/Late` has late forms with quantum calls and without the loss by commands, over ideal preprocessing. -/
noncomputable section
namespace Block.Late
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle Output Fresh)
open MoulinTracked.Signer (Kit Slot)
variable [kit : Kit]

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
abbrev scheme (Q : Caps) : Scheme τ Oracle Oracle.Answer := renote (Block.scheme Q) notes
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

/-! ## The ideal signer -/
/-- The message with its `μ` for each opened attempt, and those for which a response was released. -/
structure Signed where (opened : ℕ × Slot → Option (Bytes × Bytes)) (released : List (Bytes × Bytes))
/-- What a call and its reply add, where `last` is the newest entry of the signer's log. -/
def Signed.note (B : Signed) (last : Option (Bytes × Bytes)) : (x : MoulinTracked.Signer.Call) → x.Reply → Signed
  | .commit no j .., some _ => { B with opened := update B.opened (no, j) last }
  | .release no j, some (some _) => { B with released := (B.opened (no, j)).toList ++ B.released }
  | _, _ => B
/-- The game of `MoulinTracked.Signer`, in which the released messages stand in place of the log. -/
def signerGame (C : IdealSigner.Caps) (new : Fresh) : Game Unit MoulinTracked.Signer.Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, MoulinTracked.Signer.State.empty, (⟨fun _ => none, []⟩ : Signed))) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> MoulinTracked.Signer.answer C σ.1 x σ.2.1)
    fun o σ => MoulinTracked.Signer.wins (call <| Oracle.hash ·) new o { σ.2.1 with log := σ.2.2.released }

/-! ## The reduction -/
/-- The scheme on zero values, with the same notes. -/
abbrev shadow (Q : Caps) : Scheme τ Core.Call Core.Call.Reply := renote (Block.shadow Q) notes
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
def reduction : MoulinTracked.Signer.Adversary := Core.simulator Q (toCore Q C A)

/-! ## The claims -/
omit kit
/-- Marks a message of round 4. -/
def fourth [Kit] : (Oracle ⊕ Ask) ⊕ Channels.Act rounds Val F → Bool
  | .inr (.send a _) => a.1.attempt.isSome && (a.1.view matches .sum _ :: _)
  | _ => false
/-- **The note is exact.** A step notes a release only as `releases` says. Such a step calls ExpandA, sends its message of round 4, closes the run and does nothing else, and the mark
is the commitment hash of the run's pick. No other step sends a message of round 4. -/
def Exact : Prop := ∀ [Kit] i n x (m : Machine), (∀ l y, .release y ∈ notes n x m l ↔ releases n x m = some y) ∧
  (∀ y, releases n x m = some y → ∃ sid a msg p σ v W b, x = .inr (.sum σ) ∧ m.runs n = some (.online sid a msg (some p) [.v v, .W W]) ∧
    m.loaded sid = some b ∧ y = p.ct ∧ ∃ val : Mat → Val, m.step i n x = ora (.expandA b.hold.key.1) >>= fun A =>
      act (.send (Place.at ⟨sid, b.task, some (a, msg), [.sum σ, .v v, .W W, .loaded b.D b.dw]⟩) (val A)) >>= fun _ => (m.set n none).quiet) ∧
  (releases n x m = none → (m.step i n x).Calls fourth 0)
/-- **The scheme shows no more than the core.** -/
def ToCore : Prop := ∀ [Kit] Q C A, Q.names = 1 → forgery Q C A ≤ (core Q).chance (toCore Q C A)
/-- **The core shows no more than the ideal signer**, but for `P^-3` for each value named in a check, each load and each attempt. -/
def Simulated : Prop := ∀ [Kit] (Q : Caps) (A : Core.Adversary),
  (core Q).chance A ≤ (signerGame Q.signer .message).chance (Core.simulator Q A) + Q.checks
/-- **A forger against the scheme wins against the ideal signer** in the game that counts released responses. -/
def Online : Prop := ∀ [Kit] Q C A, Q.names = 1 → forgery Q C A ≤ (signerGame Q.signer .message).chance (reduction Q C A) + Q.checks
/-- **The reduction** makes `n + 462 M` calls of the oracles and `48 M` other calls around an adversary with `n` and `M`. -/
def Counted : Prop := ∀ [Kit] Q C A n M, (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M →
  (∀ i, Law.Calls MoulinTracked.Signer.Call.isOracle (reduction Q C A i) (n + 462 * M)) ∧ Sends MoulinTracked.Signer.Call.isOracle (reduction Q C A) (48 * M)
end Block.Late
