import Refine.MoulinSealedBound.Statement
import MoulinMajority.Sealed.OnBytes.WitnessRun
/-! # A sealed batch and an online phase on the code that end in a signature

The network of `OnBytes/WitnessRun` makes its calls on the code of three honest parties: the task, nineteen replies of a plain batch, a request and five
replies of an online phase. Each call returns, each message after the nonce that has a next reply is, behind its tags and sum, the body of the values that this reply carries, but for batched openings, the values sent to the coordinator and its own fields, and the responses give a valid signature within the budget.

Limits. They are those of `OnBytes/WitnessRun`: the witness chooses the tables, the run is the degenerate one in which the key and the nonce modulo q are 0 and
H is constant, no party is corrupt, and no packed batch, handed tag or End occurs. All tags, sums, hashes and streams under seals are 0, so no test of the layer binds anything, and the run does not show
that an honest coordinator can form the replies. The bytes u for the coordinator alone are not read. The run has 81 steps where its setup has
room for one, so it lies outside the premises of the bounds. -/
noncomputable section
namespace Refine.MoulinSealedBound
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinMajority.Sessions (types holding)
open MoulinMajority.ByteMove.Run (Tri Sit zeros)
open Refine.Moulin (Tables)

abbrev Calls := Prog (Call Tri Unit) Call.Reply
/-- Each machine takes its input. -/
def atAll (run : ℕ) (x : Sit → Command (types Tri Unit) ⊕ Bid) : Calls (Sit → Word Tri) :=
  each Tri.n fun i => .ask (.step i run (x i)) fun y => .ret (y.elim .nothing (·.1))
/-- The calls of the run. It gives the words of the batch, those of the phase and the signature. -/
def calls (key : KeyInfo) (task : Bytes) (B W : ℕ → Sit → Message Tri) (r : Request (types Tri Unit)) :
    Calls (List (Sit → Word Tri) × List (Sit → Word Tri) × Option Sig) := do
  let t : MoulinMajority.Task Tri := .batch univ key 4
  let _ ← atAll 0 fun _ => .inr (.open 0 task 0 0)
  let a ← (List.range 19).mapM fun n => atAll 0 fun j =>
    .inr (.feed 0 (.reply (framed t (t.rounds.getD n []) (B n) j ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192)))
  let _ ← atAll 1 fun _ => .inl (.sign r)
  let s ← atAll 0 fun _ => .inr (.feed 0 (.sign 0 (encode [zeros 64, counted [0], r.msg])))
  let b ← (List.range 5).mapM fun n => atAll 0 fun j => .inr (.feed 0 (.online 0 (framed t ((onlineRounds t 1 1 1).getD n []) (W n) j)))
  (a, s :: b, ·) <$> (finish t key r.msg (b.getD 0 0) (b.getD 4 0)).via fun z => .ask (.ora z) .ret
/-- In a setting that suits the code, the run ends with no call that fails to return and a valid signature on the approved message under a kept and protected key. -/
def SignsOnCode : Prop := System.Platform.numBits = 64 →
  ∃ (N : Setting Tri Unit) (X : Tables) (key : KeyInfo) (task : Bytes) (B W : _) (r : Request (types Tri Unit)),
  Suits N ∧ Refine.Moulin.Sized X.K ∧ Law.Calls Sessions.startsBatch N.form.driver 0 ∧ ∃ y ∈ (fixed (table X) (onBytes N).setup).support,
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calls key task B W r) (⟨⟨y.1, []⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N)).support,
    let t : MoulinMajority.Task Tri := .batch univ key 4
    e.2.broke = false ∧ (∀ n < 18, ∀ j, ∃ u, e.1.1.getD n 0 j = .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt t (n + 1) j) (B (n + 1) j) u 0)) ∧
    (∀ n < 6, ∀ j, e.1.2.1.getD n 0 j = .octets (body (phaseAt t n j) (W n j) [] 0)) ∧ Budget e.2.log ∧ key ∈ e.2.log.pub.1 ∧
    r.share = holding Tri Unit N.level e.2.log.pub.1 key ∧
    ∃ σ ∈ e.1.2.2, fixed (table X) (((model N.form).valid e.2.log 4 ⟨r.share, r.msg, σ⟩).via N.oracle) = .pure True
end Refine.MoulinSealedBound
