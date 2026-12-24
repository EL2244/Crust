import Graupel.Statement.IdealKeygen.Resharing.Game
import Graupel.Statement.Strong.Release.Game
/-! # Graupel across resharing: the goal by points, and a run that reads it

This is the goal of Strong.Release.Points on the log and the record of Resharing.Release. The point of a valid signature is
the string μ ‖ w₁ that verification hashes, and the picked point of an attempt is the ranked point at which its least honest
signer reads the commitment hash in step W2. An attempt excuses its point if its request names a committee on the key's line
and the record shows it released at all honest signers. The picked points are computed again from the log. -/
noncomputable section
namespace Graupel.Reshare.Strong
open Classical Finset Function Common Common.Threshold
open Graupel.Release.Marks (pointOf)
open Graupel.Reshare.Release (Entry Released)
open Graupel.Reshare.AfterKeygen (Rings dealing)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {Q α : Type} {R : Q → Type}

/-! ## The picked points -/
section
variable (l : List (Entry L)) (w : Log (scheme F))
/-- The request on which machine c started the run, with its batch. -/
def requestOf (c : Seat L) (run : ℕ) : Option (Threshold.Request (types L kem.EK) × Digest) := w.events.findSome? fun
  | .step c' run' (.inl (.sign r)) .. =>
      if c' = c ∧ run' = run then (r.aux.getLeft?.bind Sum.getRight?).map fun b => (r, b.1) else none
  | _ => none
/-- The bodies that machine c accepted for the batch rid. -/
def bodiesOf (c : Seat L) (rid : Digest) : Option Bodies :=
  (w.events.findSome? fun
    | .step c' run _ (.inl (.commitments rid' _)) _ => if c' = c ∧ rid' = rid then some run else none
    | _ => none).bind fun run => w.events.findSome? fun
      | .step c' run' (.inr (.inl (.bodies x))) (.inl .done) _ => if c' = c ∧ run' = run then some x else none
      | _ => none
/-- Attempt a of the request r is released on the openers o. -/
def ReleasedOn (r : Threshold.Request (types L kem.EK)) (o : Attempt → ByParty Opener) (a : Attempt) : Prop :=
  ∃ view v' z, z.1.attempt = a ∧ (model F).Enough w r.share (Released l w (view, o, v') z · r) ∧
    ∀ c ∈ r.signers, (model F).Honest w r.share c → Released l w (view, o, v') z c r
/-- A call of a random oracle of signing. -/
def baseOracle (z : Oracle) : Prog Oracles Oracles.Ans z.Ans := call (Sum.inl z)
/-- The points that the machines and attempts with P picked on the message, computed again for each answer of step W2. -/
def points (msg : Bytes) (P : Seat L → Threshold.Request (types L kem.EK) → (Attempt → ByParty Opener) → Attempt → Prop) :
    Code E (List Bytes) := do
  let μ ← digest shake w.pub.1.pk msg
  List.flatten <$> w.events.mapM fun
    | .step c run (.inr (.inl (.openers o))) (.inl (.valueShares _)) _ => (requestOf w c run).elim (pure []) fun (r, rid) =>
        (bodiesOf w c rid).elim (pure []) fun x => (fun p => (List.finRange 56).filterMap p) <$>
          each 56 fun a => if P c r o a then pointOf w.pub.1.A μ (r.signers.image (·.2)) rid x o a else pure none
    | _ => pure []
/-- The picked points of the released attempts on the message, in all committees on the line of the key that was born in h.
Each is read at the least honest signer of its request. A machine takes up a request only if all signers belong to its own
committee, so the least signer is the one with the lowest number. -/
def picked (h : Threshold.Holding (types L kem.EK)) (msg : Bytes) : Prog Oracles Oracles.Ans (List Bytes) :=
  ((points w msg fun c r o a => (model F).Line w true h r.share ∧ r.msg = msg ∧ ReleasedOn l w r o a ∧
    IsLeast {j | j ∈ r.signers ∧ (model F).Honest w r.share j} c).via (primitives F.base fun _ => 0)).via baseOracle
end

/-! ## The goal -/
/-- The adversary names the holding in which the key was born, a message and a list of signatures. -/
abbrev Many (L : Line) (EK : Type) := Threshold.Holding (types L EK) × Bytes × List Sig
variable (E L kem) in
/-- A goal reads the record, the adversary's output and the log, in the game for any hash and PRF. -/
abbrev Win (α : Type) := ∀ F : Prims E L kem.CT, List (Entry L) → α → Log (scheme F) → Prog Oracles Oracles.Ans Prop
/-- Under a protected key, the list holds a valid signature at a point that no released attempt picked, or two different
valid signatures at one point. -/
def pointGoal : Win E L kem (Many L kem.EK) := fun F l (h, msg, S) w => do
  let m ← S.mapM fun s => do
    let ok ← (scheme F).verify w.pub h.key msg s
    let r ← recompute (fun y => baseOracle (.H y)) h.key msg s
    pure (s, ok, r.1 ++ w1Encode r.2.1)
  let p ← picked l w h msg
  pure ((model F).Protects w true h ∧
    ((∃ e ∈ m, e.2.1 ∧ e.2.2 ∉ p) ∨ ∃ e ∈ m, ∃ e' ∈ m, e.2.1 ∧ e'.2.1 ∧ e.1 ≠ e'.1 ∧ e.2.2 = e'.2.2))

/-! ## A run -/
variable (F) in
/-- A game from the set-up on. start gives the view and the first state from the key stores, the dealer's keys and its
shares, and answer gives the replies. At the end, ended gives the log and the record, with the hash and PRF under which the
parties ran, or nothing if the run failed a test of the game. -/
structure Course (R : Q → Type) where
  σ : Type
  start : Rings L kem → Keys → (Party → RQ) → Given F × σ
  answer : (x : Q) → σ → Prog Oracles Oracles.Ans (R x × σ)
  ended : σ → Option (Σ F' : Prims E L kem.CT, Log (scheme F') × List (Entry L))
/-- The chance that the run passes the tests and A reaches the goal. -/
def Course.success (G : Course F R) (win : Win E L kem α) (A : Given F → Prog Q R α) : ℝ := (Env.random Oracles.dist).Pr do
  let k ← closed (rings L kem); let y ← (dealing L).via baseOracle
  let s := G.start k y.1 y.2
  let r ← (A s.1).serve G.answer s.2
  (G.ended r.2).elim (pure False) fun e => win e.1 e.2.2 r.1 e.2.1
end Graupel.Reshare.Strong
