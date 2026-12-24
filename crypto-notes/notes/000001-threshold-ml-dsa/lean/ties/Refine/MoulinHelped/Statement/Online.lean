import Refine.MoulinHelped.Statement.Agree
import Rust.MoulinHelped.Funs
open Common MoulinHelped
/-! # The claims on the online phase

A ready batch serves phases of six rounds among all holders, as in majority Moulin, and, at a signer, phases of four rounds
among the signers. A round reads the ready batch and may change it: a failed step erases the batch, which then
refuses all later calls. The step erases its own phase too, and so does a step that ends the phase. Each other phase of the batch is refused from then on, and is erased at its next call on this batch.
Until that call or its drop it keeps its attempts, guards and pair keys. A failed verdict erases no batch. The game keeps an erased batch live, so the code refuses more than the game does. -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {σ β τ : Type} (X : Tables)

/-- The attempts that a request names leave the batch. -/
def spent (p : ReadyBatch) (request : Bytes) : ReadyBatch := let ts := (((decodeParts request).getD []).getD 1 []).tail.map (·.val)
  { p with image := fun τ => if τ ∈ ts then none else p.image τ }
/-- The kind byte of a request: 1 for four rounds and 2 for six. -/
def onlineKind (request : Bytes) : Bytes := ((decodeParts request).getD []).getD 3 []
/-- The request names the message m and this kind, and m does not start with 255. -/
def Named (request m : Bytes) (kind : Fin 256) : Prop :=
  ((decodeParts request).getD []).getD 2 [] = m ∧ onlineKind request = [kind] ∧ m.take 1 ≠ [255]
/-- A step that leaves the batch as it is: it goes on, or it is refused as out of place. -/
def Keeps (r : core.result.Result β Abort) : Prop := r matches .Ok _ | .Err .Task | .Err .OutOfTurn
/-- A step that ends the phase with its last message. -/
def Finishes (r : core.result.Result (moulin_majority.Step τ) Abort) : Prop := r matches .Ok (.Done ..)
/-- The batch holds no key, product or mask of the deposit, and none of the random values that the deposit read. -/
def NoGuards (b : moulin_helped.deposit.Ready) : Prop :=
  alloc.vec.Vec.val b.keys.1 = [] ∧ alloc.vec.Vec.val b.keys.2 = [] ∧ alloc.vec.Vec.val b.gram = [] ∧ b.guards.val = [] ∧
  alloc.vec.Vec.val b.batch.extra.1 = [] ∧ alloc.vec.Vec.val b.batch.extra.2 = []
/-- The channel holds no pair key and no entry of its last message. This reads no other key of a channel, of which a phase of this crate gets none. -/
def NoPairKeys (c : channel.Channel) : Prop := alloc.vec.Vec.val c.pair_keys = [] ∧ c.listed.val = []
/-- A phase of six rounds, or of four, holds no attempt, guard, point, message or pair key. -/
def BareLong (s : moulin_helped.deposit.Long) : Prop :=
  (sign.Signing.live s).val = [] ∧ (sign.Signing.picks s).val = [] ∧ alloc.vec.Vec.val (sign.Signing.own s) = [] ∧ NoPairKeys (sign.Signing.ch s)
def BareShort (s : moulin_helped.short.Short) : Prop :=
  s.live.val = [] ∧ s.waiting.val = [] ∧ alloc.vec.Vec.val s.last.1 = [] ∧ alloc.vec.Vec.val s.last.2 = [] ∧ NoPairKeys s.ch
/-- The channel has the session and the place of the batch. -/
def OfBatch (c : channel.Channel) (b : moulin_helped.deposit.Ready) : Prop := c.session = b.batch.ch.session ∧ c.me = b.batch.ch.me
/-- The online phase on a ready batch, which Ready reads as the state, points and attempts that its session left, and
Erased as a batch that a failed step has erased. AtLong and AtShort read the state of a six-round and of a four-round phase. -/
structure Online (Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop) (Erased : moulin_helped.deposit.Ready → Prop)
    (AtLong : Here G → OutputShares → ReadyBatch → moulin_helped.deposit.Long → Stage G (Last Bool) → Prop)
    (AtShort : Here G → OutputShares → ReadyBatch → moulin_helped.short.Short → Stage G (Last Bool) → Prop) : Prop where
  left : letI := X.ext; ∀ b H keep p, Ready b H keep p →
    sign.Batch.left b.batch ⦃ r => nats r.val = (List.range H.l.task.attempts).filter (p.image · ≠ none) ⦄
  low : ∀ b H keep p, Ready b H keep p → ∀ τ, p.image τ ≠ none → τ < 32 ∧ τ < H.l.task.attempts
  /-- A helper keeps nothing of its term. -/
  helper : ∀ b H keep p, Ready b H keep p → H.l.party ∉ H.l.task.signers → NoGuards b ∧ b.batch.ch.listed.val = []
  /-- The caller names the message, which a signer has approved, and the kind of phase. A signer starts six rounds by sign_long and a helper by
  help_long, and each refuses the call of the other. A refused request changes nothing. -/
  long : letI := X.ext; ∀ b H keep p (request m : Slice U8) l (signer : Bool), Ready b H keep p → Given none 3 [] l →
    request.val.length < 2 ^ 60 → m.val.length < 2 ^ 60 →
    (if signer then moulin_helped.deposit.Ready.sign_long else moulin_helped.deposit.Ready.help_long) b request m ⦃ r =>
      if Named (bytes request.val) (bytes m.val) 2 ∧ (signer ↔ H.l.party ∈ H.l.task.signers) then
        Starts (AtLong H keep p) (next X ((onlineRun X.K keep p (bytes request.val)).run H).run l) r.1 ∧
        (if r.1 matches .Ok _ then Ready r.2 H keep (spent p (bytes request.val)) else r.2 = b)
      else r = (.Err .Task, b) ⦄
  short : letI := X.ext; ∀ b H keep p (request m : Slice U8) l, Ready b H keep p → Given none 3 [] l → request.val.length < 2 ^ 60 →
    m.val.length < 2 ^ 60 → moulin_helped.deposit.Ready.sign_short b request m ⦃ r =>
      if Named (bytes request.val) (bytes m.val) 1 ∧ H.l.party ∈ H.l.task.signers then
        Starts (AtShort H keep p) (next X ((onlineRun X.K keep p (bytes request.val)).run H).run l) r.1 ∧
        (if r.1 matches .Ok _ then Ready r.2 H keep (spent p (bytes request.val)) else r.2 = b)
      else r = (.Err .Task, b) ⦄
  /-- The six rounds read the batch inside the ready batch, from which later requests may have taken attempts.
  A step that goes on, or is out of place, leaves the batch as it is, and any other erases it. -/
  longRounds : letI := X.ext; ∀ b H keep p p', Ready b H keep p' → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey →
    Rounds X none (AtLong H keep p) (fun _ _ => False) (fun _ m e _ => e = .last m ∨ e = .done false ∧ m = [])
      (fun s y _ => (fun r => (r.1, r.2.1)) <$> moulin_helped.deposit.Long.round s b y) ∧
    ∀ s k y, AtLong H keep p s k → moulin_helped.deposit.Long.round s b y ⦃ r => if Keeps r.1 then r.2.2 = b else Erased r.2.2 ⦄
  shortRounds : letI := X.ext; ∀ b H keep p p', Ready b H keep p' → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey →
    Rounds X none (AtShort H keep p) (fun _ _ => False)
      (fun y m e H => e = .last m ∧ y = H.passed ∨ e = .done false ∧ m = [] ∧ y = true)
      (fun s y _ => (fun r => (r.1, r.2.1)) <$> moulin_helped.short.Short.round s b y) ∧
    ∀ s k y, AtShort H keep p s k → moulin_helped.short.Short.round s b y ⦃ r => if Keeps r.1 then r.2.2 = b else Erased r.2.2 ⦄
  /-- A phase whose step ends it, or erases the batch, is bare. -/
  bare : letI := X.ext; ∀ b H keep p p' y, Ready b H keep p' → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey →
    (∀ s k, AtLong H keep p s k → moulin_helped.deposit.Long.round s b y ⦃ r => Finishes r.1 ∨ ¬ Keeps r.1 → BareLong r.2.1 ⦄) ∧
    ∀ s k, AtShort H keep p s k → moulin_helped.short.Short.round s b y ⦃ r => Finishes r.1 ∨ ¬ Keeps r.1 → BareShort r.2.1 ⦄
  /-- An erased batch holds no attempt, guard or key, and refuses each call of a party. A phase of this batch is bare after its call, and another one is as it was. -/
  wiped : ∀ b, Erased b → NoGuards b ∧ (∀ a ∈ b.batch.attempts.val, a = none) ∧ alloc.vec.Vec.val b.batch.gram = [] ∧
    alloc.vec.Vec.val b.batch.s1 = [] ∧ alloc.vec.Vec.val b.batch.ch.pair_keys = []
  erased : letI := X.ext; ∀ b, Erased b → (∀ (request m : Slice U8) (signer : Bool), request.val.length < 2 ^ 60 → m.val.length < 2 ^ 60 →
      (if signer then moulin_helped.deposit.Ready.sign_long else moulin_helped.deposit.Ready.help_long) b request m ⦃ r => r = (.Err .Task, b) ⦄) ∧
    (∀ (request m : Slice U8), request.val.length < 2 ^ 60 → m.val.length < 2 ^ 60 →
      moulin_helped.deposit.Ready.sign_short b request m ⦃ r => r = (.Err .Task, b) ⦄) ∧
    (∀ s y, moulin_helped.deposit.Long.round s b y ⦃ r => r.1 = .Err .Task ∧ r.2.2 = b ∧ if OfBatch (sign.Signing.ch s) b then BareLong r.2.1 ∧ OfBatch (sign.Signing.ch r.2.1) b else r.2.1 = s ⦄) ∧
    ∀ s y, moulin_helped.short.Short.round s b y ⦃ r => r.1 = .Err .Task ∧ r.2.2 = b ∧ if OfBatch s.ch b then BareShort r.2.1 ∧ OfBatch r.2.1.ch b else r.2.1 = s ⦄
  /-- A batch of another session, or of another place in it, is refused. -/
  other : letI := X.ext; ∀ b H keep p b' H' keep' p' s k y, Ready b H keep p → Ready b' H' keep' p' → AtLong H keep p s k →
    H'.l.sid ≠ H.l.sid ∨ H'.l.task.partyList.idxOf H'.l.party ≠ H.l.task.partyList.idxOf H.l.party →
    moulin_helped.deposit.Long.round s b' y ⦃ r => r.1 = .Err .Task ∧ r.2 = (s, b') ⦄
  otherShort : letI := X.ext; ∀ b H keep p b' H' keep' p' s k y, Ready b H keep p → Ready b' H' keep' p' → AtShort H keep p s k →
    H'.l.sid ≠ H.l.sid ∨ H'.l.task.partyList.idxOf H'.l.party ≠ H.l.task.partyList.idxOf H.l.party →
    moulin_helped.short.Short.round s b' y ⦃ r => r.1 = .Err .Task ∧ r.2 = (s, b') ⦄
  /-- So is each phase whose channel has another session or place, an erased one too. -/
  foreign : letI := X.ext; ∀ b H keep p y, Ready b H keep p →
    (∀ s, ¬ OfBatch (sign.Signing.ch s) b → moulin_helped.deposit.Long.round s b y ⦃ r => r = (.Err .Task, s, b) ⦄) ∧
    ∀ s, ¬ OfBatch s.ch b → moulin_helped.short.Short.round s b y ⦃ r => r = (.Err .Task, s, b) ⦄
  /-- The coordinator's starts refuse a party's batch. -/
  own : letI := X.ext; ∀ b H keep p (set ts m : Slice U8), Ready b H keep p →
    moulin_helped.coordinator.long b set ts m ⦃ r => r = (.Err .Task, b) ⦄ ∧ moulin_helped.coordinator.FourRounds.start b set ts m ⦃ r => r = (.Err .Task, b) ⦄
  /-- The inner call of all starts of six rounds, other than on a key file, refuses each batch with 2 f holders or fewer. -/
  few : letI := X.ext; ∀ (b : moulin_helped.deposit.Ready) (x m : Slice U8), b.batch.ch.group.f.val < 2 ^ 30 →
    b.batch.ch.group.old.val.length ≤ 2 * b.batch.ch.group.f.val → b.signing x m ⦃ r => r = (.Err .Task, b) ⦄
end Refine.Helped
