import Graupel.Statement.Game
import Graupel.Turns.Crew.Statement.Protocol
/-! # Graupel by turns in the security game for threshold signatures

The dealer is Graupel's at threshold f + 1, at most f parties of the committee are corrupt from the start, and the caps
on blocks and attempts are Graupel's. All that Graupel/Statement/Game lists as not modelled is not modelled here. The
parties' records are Graupel's at threshold f + 1. They have no layout or labels of their own, and the parties run this scheme alone on them. A host
that also ran Graupel on such a record would sign with f + 1 parties and one honest approval.

A command to sign stands for the consent of the party's application to a batch, a signer set and a message. A member
gives it with its first online round, and an approver with its values. A helper runs the first online round on a command
that needs no consent. There are two counts of signed messages. In the first, a message is signed once each honest party
of one signer set has approved it on one batch. In the second, each honest member of the crew has also sent its last
message on the same inputs, for one attempt or more. Pass/Game counts later still, once an attempt has passed with the true value and an accept. -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common Common.Threshold

/-- The rest of a command: start a batch, open attempts as a signer, approve toward some members, or open attempts as a
helper. -/
inductive Aux
  | start (t : Task) | opening (rid : Digest) (attempts : Finset Attempt) | approval (rid : Digest) (members : Finset Party)
  | helping (signers : Finset Party) (msg : Bytes) (rid : Digest) (attempts : Finset Attempt)
abbrev types : Types where
  Id := Party
  Card := Party
  Pub := Table
  Key := PK
  Msg := Bytes
  Sig := Sig
  Label := Unit
  Aux := Aux
/-- Graupel's oracles and the oracle for masks. -/
abbrev Oracle := Graupel.Oracle ⊕ Mask
abbrev Oracle.Ans : Oracle → Type := Two Graupel.Oracle.Ans fun _ => Opener
def Oracle.dist : (z : Oracle) → PMF z.Ans | .inl z => z.dist | .inr _ => unif Opener
variable {E : Evaluator} (F : Primitives E) (Z : Sizes)
/-- The key pk as the committee holds it: any T of the parties 0 to N - 1 approve. -/
def holding (pk : PK) : Holding types := ⟨pk, Z.T, {j | j.val < Z.N}, ()⟩
/-- How the calls of a party's code are answered. -/
def primitives (keys : Party → Key) : (x : Call E ⊕ Extra) → Prog Oracle Oracle.Ans (Two Call.Ans Extra.Ans x)
  | .inl x => (Graupel.primitives F.toPrimitives keys x).via fun z => call (Sum.inl z)
  | .inr (.mask q) => call (Sum.inr q)
  | .inr (.approval j x) => pure (F.approve (F.approvalKey (keys j) x.toDirection) x)
/-- The input that a command or a message gives to a run. A party opens with consent if it lies in S and as a helper if
it does not. With no approvers, a crew has T or more members. -/
def input (p : Secrets) : Command types ⊕ Graupel.Input → Option Input
  | .inl (.other (.start t)) => if Z.approvers ∨ Z.T ≤ #t.signers then some (.other (.start t)) else none
  | .inl (.sign ⟨h, S, msg, .opening rid I⟩) => if h = holding Z p.table.pk ∧ p.id ∈ S then some (.opening S rid I msg) else none
  | .inl (.other (.helping S msg rid I)) => if p.id ∉ S then some (.opening S rid I msg) else none
  | .inl (.sign ⟨h, S, msg, .approval rid D⟩) => if h = holding Z p.table.pk then some (.approval S rid D msg) else none
  | .inl _ | .inr (.start _) | .inr (.sign ..) => none
  | .inr x => some (.other x)
def scheme : Scheme types Oracle Oracle.Ans where
  In := Graupel.Input
  Out := Output
  State := State E
  setup := (fun d => (d.1, d.2, ())) <$> (deal F.toPrimitives (Z.f + 1) Z.N).via fun z => call (Sum.inl z)
  card _ i := i
  given pub h := h = holding Z pub.pk
  coins := pure ()
  step _ r x _ s := onOracles <| (input Z s.secrets x).elim (pure ((.other .refused, []), s)) fun x =>
    (fun y => ((y.1, []), y.2)) <$> (step Z s r x).via (primitives F s.secrets.keys)
  ideal _ _ x := x.elim
  verify _ pk msg σ := accepts (fun x => call (Sum.inl (Graupel.Oracle.H x))) 55 pk msg σ

/-- The signer set, message, batch and attempts of a command to open. -/
def asked : Command types → Option (Finset Party × Bytes × Digest × Finset Attempt)
  | .sign ⟨_, S, msg, .opening rid I⟩ | .other (.helping S msg rid I) => some (S, msg, rid, I)
  | _ => none
/-- The blocks that honest parties were asked to start, counted at each party. -/
def blocks (w : Log (scheme F Z)) : ℕ :=
  (w.events.map fun | .step _ _ (.inl (.other (.start t))) .. => t.extra.val + 1 | _ => 0).sum
/-- The attempts that honest parties were asked to open, each named by its batch and number. -/
def attempts (w : Log (scheme F Z)) : Set (Digest × Attempt) :=
  {x | ∃ i run c S msg I, w.Started i run c ∧ asked c = some (S, msg, x.1, I) ∧ x.2 ∈ I}
/-- Static corruption of at most f parties, at most 2 ^ 64 blocks and at most 2 ^ 60 attempts. -/
def model : Model (scheme F Z) where
  tolerates _ B := #B ≤ Z.f
  allows w i run x := let w' := w.add (.step i run x (Output.other .refused) [])
    blocks F Z w' ≤ 2 ^ 64 ∧ (attempts F Z w').ncard ≤ 2 ^ 60
abbrev Adversary (α : Type) := Threshold.Adversary (scheme F Z) α

variable (w : Log (scheme F Z))
/-- Party c approved the signers and the message of r on the batch rid: it had the consent, and its tests passed. The
attempts or members that the command names are not part of what is approved. -/
def Approved (rid : Digest) (c : Party) (r : Request types) : Prop := ∃ run aux y, y ≠ Output.other .refused ∧
  ((∃ I, aux = .opening rid I) ∨ ∃ D, aux = .approval rid D) ∧
  .step c run (.inl (.sign { r with aux := aux })) y [] ∈ w.events
/-- The view and the crew of a first online round, the openers of the second and the values of the third. -/
abbrev Inputs := Digest × Finset Party × (Attempt → ByParty Opener) × ByAttempt (Fin P4)
/-- In one run on the batch rid, for the signers S and the message msg, member c sent its three messages on the inputs y. -/
def Finished (rid : Digest) (y : Inputs) (S : Finset Party) (msg : Bytes) (c : Party) : Prop :=
  ∃ run cmd I masked gates x x', asked cmd = some (S, msg, rid, I) ∧
    .step c run (.inl cmd) (Output.openers y.1 y.2.1 masked gates) [] ∈ w.events ∧
    .step c run (.inr (.openers y.2.2.1)) (Output.other (.valueShares x)) [] ∈ w.events ∧
    .step c run (.inr (.values y.2.2.2)) (Output.other (.responseShares x')) [] ∈ w.events
/-- Some member finished on the inputs y, for one attempt or more, and so did each honest member of their crew. -/
def Answered (rid : Digest) (y : Inputs) (S : Finset Party) (msg : Bytes) : Prop := (∃ a, (y.2.2.2 a).isSome) ∧
  (∃ c, Finished F Z w rid y S msg c) ∧ ∀ c ∈ y.2.1, ¬ w.Corrupt c → Finished F Z w rid y S msg c
/-- The moment at which a message counts as signed. -/
inductive Moment | approved | answered
/-- No request for the message reached the moment (TS-UF-4 in the hierarchy of Bellare, Tessaro and Zhu, for the request
that names a batch, a signer set and a message). -/
def Unsigned : Moment → Log (scheme F Z) → Forgery types → Prop
  | .approved, w, f => ∀ rid, (model F Z).New w (Approved F Z w rid) false 4 f
  | .answered, w, f => ∀ rid y,
      (model F Z).New w (fun c r => Approved F Z w rid c r ∧ Answered F Z w rid y r.signers r.msg) false 4 f
/-- A valid signature on a message that does not count as signed. -/
def goal (moment : Moment) : Goal (scheme F Z) (Forgery types) := (model F Z).forged 4 (Unsigned F Z moment)
/-- The chance that A reaches a goal, with the parties of C corrupt. -/
def chance {α : Type} (win : Goal (scheme F Z) α) (C : Finset Party) (A : Adversary F Z α) : ℝ :=
  (model F Z).adv (.random Oracle.dist) C win A
/-- An honest member answered the openers in a run on a batch, a signer set and a message, and at that time some honest
approver of that set had approved, on that batch and set, no message with the same μ. The event reads the approvers alone,
and not the consent of signers in the crew. It cannot occur if no approver is allowed. -/
def barred : Goal (scheme F Z) Unit := fun _ g => do
  let w := g.log
  let named := w.events.filterMap fun
    | .step _ _ (.inl (.sign r)) .. => some r.msg | .step _ _ (.inl (.other (.helping _ msg ..))) .. => some msg | _ => none
  let μ ← named.mapM fun m => (m, ·) <$> digest (fun x => call (Sum.inl (Graupel.Oracle.H x))) w.pub.pk m
  pure (∃ c run cmd S msg rid I view A masked gates o x earlier, asked cmd = some (S, msg, rid, I) ∧
    .step c run (.inl cmd) (Output.openers view A masked gates) [] ∈ w.events ∧
    .step c run (.inr (.openers o)) (Output.other (.valueShares x)) [] :: earlier <:+ w.events ∧ ∃ j ∈ S \ A, ¬ w.Corrupt j ∧
    ∀ m d, (msg, d) ∈ μ → (m, d) ∈ μ → ¬ Approved F Z ⟨w.pub, earlier⟩ rid j ⟨holding Z w.pub.pk, S, m, .opening rid I⟩)
end Graupel.Turns.Crew
