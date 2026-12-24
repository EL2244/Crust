import MoulinMajority.Sealed.Adaptive.OnBytes.Witness
/-! # Copies, End and a later fall

A fall is an adaptive corruption, and a machine forks if two of its steps in one session carry one number. End asks a process to disclose its seeds and run keys, under a stream that opens only with the tags of all other parties.
The second clause of the budget asks that each session has a signer that never falls and does not fork. This control shows that the clause can fail at f falls, and not that the bounds need it. Two of three machines fork by a copy that takes End, beside a third that does not, and the budget holds. Then the third
falls. Only f machines have fallen, the budget fails, and the recorded words open to the seeds and run keys of a batch that is ready.

*Limits.* The run is the degenerate one of `Witness`, at chosen tables and outside the caps of its setup. Pair keys, seeds, run keys, tags, sums and streams under seals are 0 in the proof. So the network needs no shown key, and the words also open
before the fall and within the budget. The run gives no contrast on what the fall adds. `OpensAtFall` and
`NeedsEachTag` in `Witness` speak of each table. The key is 0 too, so the last step of `Tight` in `Sealed/Adaptive/Witness`, from the run keys to the key, is not carried to bytes. One plain batch is played, with no phase.
The count of at most two forked signers is free after one fall of three, and the failed budget says that both standing machines fork. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} (N : Setting G V)

/-- Machine j takes an input, and the network hears its word with the task, the identifier and the number of the step. -/
def hears (j : Party G) (x : Command (types G V) ⊕ Bid) : Net N (Option (Said G)) := .ask (.step j 0 x) fun y => .ret (y.map (·.1))
/-- Each machine j of E gives End to its process p j. -/
def ending (E : Finset (Party G)) (p : Party G → ℕ) : Net N (Party G → Option (Said G)) :=
  each G.n fun j => if j ∈ E then hears N j (.inr (.feed (p j) .stop)) else pure none
/-- The network takes the stream off each recorded word y of the task t under the identifier rid, with the tags in the other words and the pair keys in the shown stores. -/
def unsealed (t : Task G) (rid : Dig) (y : Party G → Option (Said G)) (shown : Party G → Option (Store G)) : Octets G (Party G → Bytes) :=
  each G.n fun i => opening .failed rid t.parties i true (fun j => (y j).elim [] (said ·.1)) shown
/-- The bytes b are 48 zero bytes, then the seeds and the run keys of process p in the state s of machine j. -/
def Discloses (o : Tables G) (j : Party G) (s : Store G × Desk G V) (p : ℕ) (b : Bytes) : Prop :=
  ∃ a ∈ s.2.procs p, ∃ d, fixed o ((disclosed a j).via (answer N j s.1)) = .pure d ∧ b = List.replicate 48 0 ++ d
/-- The input of machine j in turn k: the task and the first reply, a copy of process 0 to process 1, and the replies 2 to 19 at process 0. -/
def Course.late (c : Course) (k : ℕ) (j : Party three) : Command (types three Unit) ⊕ Bid :=
  if k < 2 then c.input k j else if k = 2 then .inr (.copy 0 1) else c.input (k - 1) j
/-- These 21 turns. -/
def copied (c : Course) (N : Setting three Unit) : Net N Unit := discard ((List.range 21).mapM fun k => each three.n fun j => hears N j (c.late k j))
/-- Three machines are copied after their deal, and the batch becomes ready. The copies at the two machines other than i take End and say bytes. Nobody has fallen, and the budget holds. Then machine i falls.
One machine has fallen and two fork, so f + e = T, and the budget fails. Each recorded word opens to the seeds and the run keys of the ready process. -/
def LateFall : Prop := ∃ (N : Setting three Unit) (o : _) (c : Course), N.Apart ∧ Law.Calls startsBatch N.driver 0 ∧ ∀ o', Alike o o' →
  ∃ w ∈ (fixed o' (play N fun _ => copied c N)).support, ∃ key rid, let t : Task three := .batch univ key 4
    ∀ i, ∃ y ∈ outcomes o' (ending N {i}ᶜ fun _ => 1) w.2, (∀ j ≠ i, ∃ m n, y.1 j = some (.octets m, some (t, rid, n))) ∧
      fallen y.2 = ∅ ∧ Budget (asRead y.2).log ∧ (∀ j, ∃ a ∈ (y.2.state j).2.procs 0, ready a.memory ∧ a.rid = rid) ∧
      ∃ z ∈ outcomes o' (fall N i) y.2, fallen z.2 = {i} ∧ Forked (asRead z.2).log (fun _ => 2) ∧ ¬ Budget (asRead z.2).log ∧
        ∃ b, fixed o' (unsealed t rid y.1 fun j => if j = i then z.1.map (·.1) else none) = .pure b ∧ ∀ j ≠ i, Discloses N o' j (z.2.state j) 0 (b j)
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
