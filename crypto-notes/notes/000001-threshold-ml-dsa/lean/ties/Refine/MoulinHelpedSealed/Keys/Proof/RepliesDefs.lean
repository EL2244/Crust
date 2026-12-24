import Refine.MoulinHelpedSealed.Keys.Proof.KeyDefs
import Refine.MoulinHelpedSealed.Proof.RepliesBase
/-! # Key generation: where the process stands -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinHelped.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Face tagIn)
open MoulinHelped.ByteBlame.Road.Sight (Alike)
open MoulinHelped.Sessions (Memory Mac)
variable {G : Setup} {α : Type}

/-- The step of a list of the tag test under the number n. -/
def restep (n : ℕ) : MoulinHelped.Step → MoulinHelped.Step | .tag k _ x s => .tag k n x s | s => s
/-- The steps past the commit point, where the share is tested and stored under the number n. -/
def renum (n : ℕ) : PostCommit G Unit → PostCommit G (Option ReadyBatch)
  | .done _ => .done none
  | .fail => .fail
  | .send s k => .send { s with step := restep n s.step } fun r l => renum n (k r l)
  | .ask (.store key x) k => .ask (.store { key with runNo := n, keyNo := n } x) fun u => renum n (k u)
  | .ask (.report key) k => .ask (.report { key with runNo := n, keyNo := n }) fun u => renum n (k u)
  | .ask x k => .ask x fun u => renum n (k u)
/-- The rest of the steps after the message that follows n replies. -/
def Rests (t : MoulinHelped.Task G) (i : Party G) (sid : Dig) (n : ℕ) (k : Refine.Helped.Key.Rest G) : Prop :=
  n = 23 ∧ k = after24 t i sid ∨ n = 24 ∧ (∃ d, k = after25 t i sid d) ∨ n = 25 ∧ (∃ d ω g, k = after26 t i d ω g) ∨ n = 26 ∧ (∃ d ω g, k = after27 t i d ω g) ∨
    ∃ j d key z, (1 ≤ j ∧ j ≤ 4) ∧ n = 26 + j ∧ k = Refine.Helped.Tags.testRest t i 0 6 (keyTagged d) (skip (4253, 2597) d) 0 (storing t.parties key (keyTagged d)) (4 - j) z
namespace Machine
variable (M : Machine G) (b : Purse G)
/-- The process before its first reply. -/
structure First (a : Held G) (H : Here G) : Prop where
  (batch : a.proc.memory.batch = none) (phases : ∀ k, a.proc.memory.phases k = none) (past : a.proc.past = []) (ring : a.ring = fun _ => none)
  (parts : a.proc.parts = M.T.making (G := G) M.cx)
  state : ∃ secret, H = greeting M.X M.i a.proc.t a.proc.parts (List.ofFn a.proc.nonce) secret (keyIn (M.T.bytes M.pk)) fun _ => []
  sent : ∀ j ∈ mates M.i a.proc.t, List.ofFn (a.sent j) = (H.sent j).1 ∧ ((j, a.sent j), (H.sent j).2) ∈ b.made
/-- The run c before the commit point. -/
structure Early (a : Held G) (H : Here G) (c : Sessions.Batch G) : Prop where
  (batch : a.proc.memory.batch = some c) (phases : ∀ k, a.proc.memory.phases k = none)
  (transcript : c.transcript = ⟨a.proc.t, a.proc.past ++ [({} : Broadcast G)]⟩) (count : H.l.n = a.proc.past.length + 1)
  (last : (M.beneath b a).Last c H (decide (H.l.n = 22))) (own : Alike a.proc.t M.i c.own H.own) (quiet : ∀ r ∈ a.proc.past, r.request.1 = [])
  pads : ∀ j ∈ a.proc.t.parties, j ≠ M.i → (c.own.streams j).1 .online = (H.own.streams j).1 .online ∧ (c.own.streams j).2 .online = (H.own.streams j).2 .online
/-- The run c past the commit point. -/
structure Late (a : Held G) (H : Here G) (c : Sessions.Phase G) : Prop where
  (batch : a.proc.memory.batch.isSome) (load : a.proc.memory.phases 0 = some c) (task : c.transcript.task = a.proc.t)
  (count : c.transcript.past.length = H.l.n ∧ a.proc.past.length + 1 = H.l.n) (last : (M.beneath b a).Last c H false)
  (quiet : ∀ r ∈ c.transcript.past, r.request.1 = [])
def Placed (a : Held G) (H : Here G) : Place G → Prop
  | .early k => if H.l.n = 0 then M.First b a H ∧ k = fun _ _ => afterFirst a.proc.t M.i else ∃ c, M.Early b a H c ∧ c.wait = some k ∧
      ∃ s, (a.proc.t.plan.party a.proc.t M.i).after (Packed.heardOf c.transcript.past.reverse) = .send s k
  | .late sid keep k => sid = a.proc.rid ∧ Rests a.proc.t M.i sid H.l.n k ∧ Linking.Tidy keep ∧
      ∃ c, M.Late b a H c ∧ c.own = keep ∧ c.wait = some fun r l => renum (code sid) (k r l)
  | .stored => ∃ c key, M.Late b a H c ∧ c.wait = some fun r l => renum (code a.proc.rid) (after28 key r l)
def Beside (a : Held G) (H : Here G) (pl : Place G) : Prop := M.Standing b a H ∧ M.Placed b a H pl

/-! ## One reply -/
/-- The streams to and from each party under the names κ. -/
def flows (κ : Ring G) (rid : Dig) (j : Party G) : PairStreams × PairStreams := (M.asks b (.flow j (κ j) rid true), M.asks b (.flow j (κ j) rid false))
/-- The answers to the inner steps of a, which test tags on the hash old. -/
abbrev answers (a : Held G) (old : Dig) := Ev.answers M.X.ora (M.flows b a.ring a.proc.rid) (fun _ _ => 0) ((M.beneath b a).tests old (faceOf a.proc.memory 0))
/-- The wide integers of the step that moves to the hash th. -/
def wideFor (a : Held G) (th : Dig) : Vals := if Sealed.OnBytes.commits a.proc.memory then M.asks b (.wide a.proc.source th) else 0
/-- The inner step on a reply. -/
def stepped (a : Held G) (th : Dig) (r : Broadcast G) (u : Bool → Party G → Vals) (tags : Party G → Mac) : Moved G :=
  Hop.eval (M.answers b a a.proc.th) (replied M.i a.proc.t a.proc.memory a.share a.proc.rid (M.wideFor b a th) r u tags)
/-- The process after the reply r, on the hash th and with the memory m. -/
def moved (a : Held G) (th : Dig) (r : Broadcast G) (m : Memory G) : Held G :=
  { a with proc := { a.proc with th := th, past := r :: a.proc.past, memory := m } }
/-- The claim on a reply at the place pl. -/
def RepliesAt (a : Held G) (H : Here G) (pl : Place G) (armed : List (Request (types G Unit))) (y inner : Bytes) (row : List Dig) (seed : Dig) : Prop :=
  let c := unframe inner; let o := M.takes b armed a (.reply y)
  match H.testAt M.X c.1 c.2 with
  | .error _ => Drops a o
  | .ok x => M.Goes b M.Beside a (keyAfter M.X H (M.seeds M.i) seed x c.1 (row.flatMap List.ofFn)) (H.landingAt M.X x c.1).r (H.landingAt M.X x c.1).lst o pl
/-- The premises of the claim. -/
structure Given (a : Held G) (H : Here G) (pl : Place G) (s : moulin_helped.keygen.KeyGen) (y inner : Bytes) (row : List Dig) (seed : Dig) : Prop where
  (suits : Suits M.T G M.X.K) (keeps : M.Keeps b) (once : Once b) (beside : M.Beside b a H pl) (shown : Shown M.X M.T.home s H pl) (short : y.length < 2 ^ 60)
  (passes : (M.beneath b a).Passes a.proc y inner row)
  seed : a.proc.depth = 22 → seed = (M.beneath b a).asks (.seeds a.proc.source ((M.beneath b a).nextHash a.proc inner row)) 0
end Machine
end Refine.MoulinHelpedSealed.Keys
