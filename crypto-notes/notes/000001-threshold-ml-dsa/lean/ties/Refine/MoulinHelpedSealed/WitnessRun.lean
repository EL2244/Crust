import Refine.MoulinHelpedSealed.Statement
import MoulinHelped.Sealed.OnBytes.WitnessRun
/-! # A sealed batch, the deposit and four rounds on the code that end in a signature

The network of `OnBytes/WitnessRun` makes its calls on the code of three honest parties with a key at 2 of 3: the task, nineteen replies of a plain batch, a request for four rounds and three
replies. Each call returns. Each message after the nonce that has a next reply is, behind its tags and zero bytes, the body of the values that this reply carries, but for batched openings, the values sent to the coordinator and its own fields.
The helper seals a term, which round 4 needs, and then says nothing, the last messages of the signers are not the zeros of a failed verdict, and the sums give a valid signature within the budget, with no fork. In a second run on the same batch a request for six rounds comes with no approval. The helper alone answers it, and after an
empty reply the code has marked its batch as erased.

Limits. They are those of `OnBytes/WitnessRun`: the witness chooses the tables, the run is the degenerate one in which the challenge, the MAC keys, the products, the nonce and the response are 0, the term of the helper is a pad alone and
H is constant, no party is corrupt, and the approval goes to the helper too. No packed batch, handed tag, End or failed verdict occurs, no signer starts six rounds, and these end at the first reply. The claim on the second run names neither the task nor the state of the signers. All tags, sums, hashes, contexts and streams under seals are 0, so no test of the layer binds anything, and the run does not show
that an honest coordinator can form the replies. The bytes u for the coordinator alone are not read. The run has 75 inputs, and its setting meets
the premises of the bounds with room for 2^59. -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types holding)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros)
open Refine.Helped (Tables)

abbrev Calls := Prog (Call Tri Unit) Call.Reply
/-- Each machine takes its input. -/
def atAll (run : ℕ) (x : Sit → Command (types Tri Unit) ⊕ Bid) : Calls (Sit → Word Tri) :=
  each Tri.n fun i => .ask (.step i run (x i)) fun y => .ret (y.elim .nothing (·.1))
/-- The calls of the run. It gives the words of the batch, those of the phase and the signature. -/
def calls (key : KeyInfo) (task : Bytes) (B W : ℕ → Sit → Message Tri) (r : Request (types Tri Unit)) :
    Calls (List (Sit → Word Tri) × List (Sit → Word Tri) × Option Sig) := do
  let t := tb key
  let _ ← atAll 0 fun _ => .inr (.open 0 task 0 0)
  let a ← (List.range 19).mapM fun n => atAll 0 fun j =>
    .inr (.feed 0 (.reply (framed t (t.rounds.getD n []) (B n) j ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192)))
  let _ ← atAll 1 fun _ => .inl (.sign r)
  let s ← atAll 0 fun _ => .inr (.feed 0 (.sign 0 (encode [zeros 64, counted [0], r.msg, [1]])))
  let b ← (List.range 3).mapM fun n => atAll 0 fun j => .inr (.feed 0 (.online 0 (framed t ((fastRounds t 1 1).getD n []) (W n) j)))
  (a, s :: b, ·) <$> (finish t key r.msg (a.getD 18 0) s (b.getD 2 0)).via fun z => .ask (.ora z) .ret
/-- In a setting that suits the code, the run ends with no call that fails to return and a valid signature on the approved message under a kept and protected key. -/
def SignsOnCode : Prop := System.Platform.numBits = 64 →
  ∃ (N : Setting Tri Unit) (X : Tables) (key : KeyInfo) (task : Bytes) (B W : _) (r : Request (types Tri Unit)),
  Suits N ∧ Refine.Helped.Sized X.K ∧ Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧
  (((tb key).holders \ (tb key).signers).Nonempty ∧ ∀ l s v i, fixed (table X) (N.value (.cover l s v i)) = .pure (0 : MoulinHelped.Stream)) ∧ ∃ y ∈ (fixed (table X) (onBytes N).setup).support,
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calls key task B W r) (⟨⟨y.1, []⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N)).support,
    e.2.broke = false ∧ Worded key B W e.1.1 e.1.2.1 ∧ Budget e.2.log ∧ key ∈ e.2.log.pub.1 ∧
    r.share = holding Tri Unit N.level e.2.log.pub.1 key ∧
    (∃ σ ∈ e.1.2.2, fixed (table X) (((model N.form).valid e.2.log 4 ⟨r.share, r.msg, σ⟩).via N.oracle) = .pure True) ∧
    (∀ i run x u t rid n l, .step i run x (u, some (t, rid, n)) l ∈ e.2.log.events → t = tb key) ∧ Forked N.form e.2.log fun _ => 0
/-- The task and the replies of the batch, and then, with no approval, a request for six rounds at each machine. -/
def helps (key : KeyInfo) (task : Bytes) (B : ℕ → Sit → Message Tri) : Calls (Sit → Word Tri) := do
  let t := tb key
  let _ ← atAll 0 fun _ => .inr (.open 0 task 0 0)
  let _ ← (List.range 19).mapM fun n => atAll 0 fun j =>
    .inr (.feed 0 (.reply (framed t (t.rounds.getD n []) (B n) j ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192)))
  atAll 0 fun _ => .inr (.feed 0 (.sign 0 (encode [zeros 64, counted [0], [], [2]])))
/-- Process 0 of machine j holds a ready batch, and x says whether the code has marked it as erased. -/
def Marked {N : Setting Tri Unit} (w : World N) (j : Sit) (x : Bool) : Prop := ∃ s b phases, (w.bench j).procs 0 = some s ∧ s.stands = .ready b phases ∧ b.dropped = x
/-- The signers are silent and the helper sends its first message. An empty reply then gets no word, and the code marks the helper's batch as erased. -/
def HelpsOnCode : Prop := System.Platform.numBits = 64 → ∃ (N : Setting Tri Unit) (X : Tables) (key : KeyInfo) (task : Bytes) (B : _),
  Suits N ∧ Refine.Helped.Sized X.K ∧ Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ ((tb key).holders \ (tb key).signers).Nonempty ∧ ∃ y ∈ (fixed (table X) (onBytes N).setup).support,
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (helps key task B) (⟨⟨y.1, []⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N)).support,
    e.2.broke = false ∧ Budget e.2.log ∧ ∀ j, if j ∈ (tb key).signers then e.1 j = .nothing else (∃ m, e.1 j = .octets m) ∧ Marked e.2 j false ∧
      let w := World.move X (.step j 0 (.inr (.feed 0 (.online 0 [])))) e.2
      w.1.map (·.1) = some .nothing ∧ w.2.broke = false ∧ Marked w.2 j true
end Refine.MoulinHelpedSealed
