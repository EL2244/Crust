import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesValues
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesFormats
/-! # Resharing: where the process stands -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le number nums
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here taskParts Sound RoundOk isTagged partyList greeted afterFirst)
open Refine.Helped.ShutKey (keyAfter greeting)
open Refine.Helped.ShutMove (InnerAt Shown listedKey)
open Refine.Helped.Reshare (Pos kept summing afterSum afterGreet afterDeal afterLock dealing locking moved storing' afterStore)
open MoulinHelped.Sealed.OnBytes (unframe total Mark Face tagIn Listing lastEntry commits faceAt others bytesOf hashIn xofIn prfIn Label want)
open MoulinHelped.ByteBlame.Road.Sight (Alike KeysAlike)
open MoulinHelped.Sessions (Memory Mac pairOf)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
open Refine.HelpedLayer (first)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
open Rounds
/-- The steps past the commit point, where the share is stored under the number n of the run. -/
def renumMove (n : ℕ) : PostCommit G Unit → PostCommit G (Option ReadyBatch)
  | .done _ => .done none
  | .fail => .fail
  | .send s k => .send s fun r l => renumMove n (k r l)
  | .ask (.store key x) k => .ask (.store { key with runNo := n } x) fun u => renumMove n (k u)
  | .ask (.report key) k => .ask (.report { key with runNo := n }) fun u => renumMove n (k u)
  | .ask x k => .ask x fun u => renumMove n (k u)
theorem test_renum (t : MoulinHelped.Task G) (i : Party G) (of m x s more) (go : PostCommit G Unit) (go' : PostCommit G (Option ReadyBatch)) (n : ℕ) (h : renumMove n go = go') :
    ∀ j z r l, renumMove n (Refine.Helped.Tags.testRest t i of m x s more go j z r l) = Refine.Helped.Tags.testRest t i of m x s more go' j z r l
  | 0, z, r, l => by
    simp only [Refine.Helped.Tags.testRest]
    cases fit G.point t.testers (t.degree true) l with
    | none => rfl
    | some c => simp only [Option.elim_some]; split_ifs; exacts [h, rfl]
  | j + 1, z, r, l => by
    simp only [Refine.Helped.Tags.testRest]
    cases fit G.point t.testers (t.degree true) l with
    | none => rfl
    | some c => exact congrArg (PartySteps.send _) (funext₂ fun r l => test_renum t i of m x s more go go' n h j _ r l)
theorem test_map (t : MoulinHelped.Task G) (i : Party G) (of m x s more) (go : PostCommit G Unit) : ∀ j z r l,
    ((fun _ => none) <$> Refine.Helped.Tags.testRest t i of m x s more go j z r l : PostCommit G (Option ReadyBatch)) =
      Refine.Helped.Tags.testRest t i of m x s more ((fun _ => none) <$> go) j z r l
  | 0, z, r, l => by
    simp only [Refine.Helped.Tags.testRest]
    cases fit G.point t.testers (t.degree true) l with
    | none => rfl
    | some c => simp only [Option.elim_some]; split_ifs <;> rfl
  | j + 1, z, r, l => by
    simp only [Refine.Helped.Tags.testRest]
    cases fit G.point t.testers (t.degree true) l with
    | none => rfl
    | some c => exact congrArg (PartySteps.send _) (funext₂ fun r l => test_map t i of m x s more go j _ r l)
theorem moving_renum (t : MoulinHelped.Task G) (i : Party G) (key : KeyInfo) (ρ n : ℕ) : ((fun _ => none) <$> resharing t i key ρ n : PostCommit G (Option ReadyBatch)) =
    .send (summing t i ρ) fun r l => renumMove n (afterSum t i key ρ r l) := by
  refine congrArg (PartySteps.send _) (funext₂ fun d _ => ?_)
  show ((fun _ => none) <$> (MoulinHelped.require (i ∈ t.receivers) >>= _ : PostCommit G Unit) : PostCommit G (Option ReadyBatch)) = _
  unfold afterSum MoulinHelped.require
  split
  swap; · rfl
  rw [Refine.Helped.Reshare.tested, Refine.Helped.Tags.tagTest_eq, Refine.Helped.Tags.tagTest_eq]
  exact congrArg (PartySteps.send _) (funext₂ fun r l => (test_map ..).trans (test_renum t i key.keyNo 7 (Refine.Helped.Reshare.heldOf d.sum) (skip (5912, 2608) d.sum) Refine.Helped.Reshare.moreOf
    (Refine.Helped.Reshare.stores t key ρ d.sum) _ n (by rfl) 3 [] r l).symm)
namespace Machine.Move
variable (M : Machine G) (b : Wallet G) (p : Refine.Helped.Reshare.Fixed G)
/-- The rest of the steps after the message that follows n replies. -/
def Rests (n : ℕ) (k : Refine.Helped.Reshare.LateRest G) : Prop :=
  M.i ∈ p.t.receivers ∧ (n = 3 ∧ k = afterSum p.t M.i p.key p.ρ ∨ ∃ j d z, (1 ≤ j ∧ j ≤ 4) ∧ n = 3 + j ∧ k = Refine.Helped.Reshare.afterList p p.t M.i d j z)
/-- The last step of the run c is the one that H has sent. -/
def Last {O Q β : Type} {R : Q → Type} (c : MoulinHelped.Run G O O Q R β) (H : Here G) : Prop :=
  c.party = M.i ∧ ∃ s l, c.log = (s, H.l.last) :: l ∧ s.echo = H.echo ∧ s.lists = H.lists ∧ s.spread = H.spread ∧ H.l.picks = [] ∧ H.spread = false ∧
    Fit H.l.task H.l.party H.l.n H.echo H.lists H.l.last
/-- The process before its first reply. -/
structure First (a : Held G) (H : Here G) : Prop where
  (batch : a.proc.memory.batch = none) (phases : ∀ k, a.proc.memory.phases k = none) (past : a.proc.past = [])
  parts : ∃ view, view.length = 64 ∧ a.proc.parts = taskParts M.X a.about.1 p.new view p.t ++ [text "sealed"]
  knows : M.Knows b a.about.1 p.key.committee ∧ M.Knows b p.new p.ρ
  state : ∃ secret key keys, H = greeting M.X M.i a.proc.t a.proc.parts (List.ofFn a.proc.nonce) secret key keys
  fresh : M.i ∈ p.t.receivers → ∀ j, a.ring j = none
  keys : M.i ∈ p.S → ∀ j ∈ p.S, j ≠ M.i → H.keys j = List.ofFn (M.keyAt b j (a.ring j))
  sent : ∀ j ∈ mates M.i a.proc.t, M.Made b (Sealed.OnBytes.ChosenMoves.listing a.proc.t a.about j) j (a.sent j) (H.sent j)
/-- The run c before the commit point. -/
structure Early (a : Held G) (H : Here G) (c : Sessions.Batch G) : Prop where
  (batch : a.proc.memory.batch = some c) (phases : ∀ k, a.proc.memory.phases k = none)
  (transcript : c.transcript = ⟨a.proc.t, a.proc.past ++ [({} : Broadcast G)]⟩) (count : H.l.n = a.proc.past.length + 1)
  (last : Last M c H) (own : Alike a.proc.t M.i c.own H.own) (quiet : ∀ r ∈ a.proc.past, r.request.1 = [])
  pads : ∀ j ∈ everyone a.proc.t, j ≠ M.i → (c.own.streams j).1 .online = (H.own.streams j).1 .online ∧ (c.own.streams j).2 .online = (H.own.streams j).2 .online
/-- The run c past the commit point. -/
structure Late (a : Held G) (H : Here G) (c : Sessions.Phase G) : Prop where
  (batch : a.proc.memory.batch.isSome) (load : a.proc.memory.phases 0 = some c) (task : c.transcript.task = a.proc.t)
  (count : c.transcript.past.length = H.l.n ∧ a.proc.past.length + 1 = H.l.n) (last : Last M c H) (quiet : ∀ r ∈ c.transcript.past, r.request.1 = []) (fresh : c.result = none)
def Placed (a : Held G) (H : Here G) : Pos G → Prop
  | .early k _ => if H.l.n = 0 then First M b p a H ∧ k = afterGreet p.t M.i else ∃ c, Early M a H c ∧ c.wait = some k ∧
      (H.l.n = 1 ∧ k = afterDeal p.t ∨ H.l.n = 2 ∧ k = afterLock p.t)
  | .late keep k => Rests M p H.l.n k ∧ ∃ c, Late M a H c ∧ c.own = keep ∧ c.wait = some fun r l => renumMove (code a.proc.rid) (k r l)
  | .stored _ => H.l.n = 8 ∧ M.i ∈ p.t.receivers ∧ ∃ c, Late M a H c ∧ c.wait = some fun r l => renumMove (code a.proc.rid) (afterStore p.key p.ρ r l)
def Beside (a : Held G) (H : Here G) (y : Pos G) : Prop := Standing M b p a H ∧ (a.proc.depth ≠ 0 → Paired M a) ∧ Placed M b p a H y

/-! ## One reply -/
def flows (κ : Ring G) (rid : Dig) (j : Party G) : PairStreams × PairStreams := (M.asks b (.flow j (κ j) rid true κ.new), M.asks b (.flow j (κ j) rid false κ.new))
/-- The test of the tag y from party j on the entry e, on the hash old in the run f. -/
def tests (a : Held G) (old : Dig) (f : Face G) (j : Party G) (e : Vals) (y : Mac) : Bool := M.asks b (.old a.ring (.check j old (M.W.said f j e) y))
abbrev answers (a : Held G) (old : Dig) := Ev.answers M.X.ora (flows M b a.ring a.proc.rid) (fun _ _ => 0) (tests M b a old (faceOf a.proc.memory 0))
/-- The tags of the message m of the run f on the hash v. -/
def tagsFor (a : Held G) (v : Dig) (f : Face G) (m : MoulinHelped.Message G) : Party G → Mac :=
  if M.i ∈ f.echo then fun j => M.asks b (.old a.ring (.tag j v (M.W.said f M.i (m.entry j)))) else 0
def stepped (a : Held G) (r : Broadcast G) (u : Bool → Party G → Vals) (tags : Party G → Mac) : Moved G :=
  Hop.eval (answers M b a a.proc.th) (replied M.i a.proc.t a.proc.memory a.share a.proc.rid 0 r u tags)
def movedTo (a : Held G) (th : Dig) (r : Broadcast G) (m : Memory G) : Held G := { a with proc := { a.proc with th := th, past := r :: a.proc.past, memory := m } }
def listing (a : Held G) (inner : Bytes) (l : List Dig) : Listing G := ⟨fun j => l.getD ((row a).idxOf j) 0, (unframe inner).1, l⟩
def nextHash (a : Held G) (inner : Bytes) (l : List Dig) : Dig := M.spot (.hash (.view a.proc.th (unframe inner).1 l))
/-- The claim on a reply at the position y, where the step has the result o. -/
def RepliesAt (a : Held G) (H : Here G) (y : Pos G) (o : Result G) (inner : Bytes) (l : List Dig) (seed : Dig) : Prop := let c := unframe inner
  match H.testAt M.X c.1 c.2 with
  | .error _ => Drops a o
  | .ok x => Goes M b (Beside M) p a (keyAfter M.X H p.kem seed x c.1 (l.flatMap List.ofFn)) (H.landingAt M.X x c.1).r (H.landingAt M.X x c.1).lst o y
/-- The premises of the claim. -/
structure Given (a : Held G) (H : Here G) (pos : Pos G) (s : moulin_helped.reshare.Reshare) (y inner : Bytes) (l : List Dig) : Prop where
  (suits : M.Ok) (keeps : M.Keeps b) (beside : Beside M b p a H pos) (shown : Shown M.X p s H pos) (short : y.length < 2 ^ 60) (passes : Passes M b a y inner l)
end Machine.Move
end Refine.MoulinHelpedSealed.ChosenMoves
