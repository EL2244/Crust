import GyreHelped.Links.Proof.Top
import GyreHelped.Links.Proof.Opens
import GyreHelped.Links.Proof.Hide.Top
import GyreHelped.Links.Proof.Route.Rare
import GyreHelped.Links.Proof.Route.Relabel
import GyreHelped.Links.Proof.Tables.Blocks
import GyreHelped.Links.Proof.Tables.Lifts
import GyreHelped.Links.Proof.Follow.Top
import GyreHelped.Links.Proof.Follow.Ops
import GyreHelped.Links.Proof.Follow.Facts
import GyreHelped.Links.Proof.Follow.Batch
import GyreHelped.Links.Proof.Follow.BatchStart
import GyreHelped.Links.Proof.Follow.Keygen
import GyreHelped.Links.Proof.Follow.Handoff
import GyreHelped.Links.Proof.Follow.Rounds
import GyreHelped.Links.Proof.Follow.End
/-! # The claims on real links -/
namespace GyreHelped.Links
open Common Common.Channels GyreHelped.Engine

theorem moves {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (X : Ctx p L κ) (mv : Move p L κ) (hm : mv.Firm) : Moves X mv := by
  have O := ops X; have F := facts X
  cases mv with
  | oracle x => exact moves_oracle O F x
  | raw x => exact moves_raw O F x
  | first => exact hm.elim
  | second => exact hm.elim
  | third x r c t => exact Keygen.third O F x r c t
  | start j r t => exact moves_start O F j r t
  | join n ns => exact moves_join O F n ns
  | step n st => cases n with
    | inl n => exact moves_batch O F n st
    | inr n => exact Keygen.step O F n st
  | handoff n rq => exact Hand.moves_handoff O F n rq
  | nonce i r => exact Hand.moves_nonce O F i r
  | accept i r rid rq pub τ => exact Hand.moves_accept O F i r rid rq pub τ
  | receive i r kid pk y m τ => exact Hand.moves_receive O F i r kid pk y m τ
  | round1 a msg => exact moves_round1 O F a msg
  | round2 a e => exact moves_round2 O F a e
  | round3 a psi psi' => exact moves_round3 O F a psi psi'
theorem follows : Follows := follows_of (fun _ _ _ X => moves X) fun _ _ _ X _ _ _ _ _ _ h => wins_of_rel (facts X) h
theorem mimics : Mimics := mimics_of flattens relabels rare blocks follows lifts keeps'
theorem linked : Linked := linked_of Kem.provides hides mimics
theorem decapsulates : Decapsulates := fun p L sl κ cap H E 𝒜 count n a hA m w => by
  have := decaps (net p L) κ (game cap.n H E sl count n 𝒜) cap.runs a (fun keys => game_calls
    (oc := Sum.elim Net.Ask.opens fun _ => false) _ _ _ _ _ _ _ (fun _ h => h) ?_) m w
  · simpa only [show Fintype.card (net p L).P = p.M + p.N from Fintype.card_fin _] using this
  have := Prog.Calls.serve (o' := Sum.elim Net.Ask.opens fun _ => false) (k := 1)
    (h := answerWith (fun _ => True) cap.n H E sl) (fun mv s => ?_) (hA keys) .empty
  · rwa [one_mul] at this
  cases mv
  case first => exact .map (.call_zero rfl _)
  case second => exact .map (.call_one _)
  case third => exact .ite (calls_after (.call_one _) fun _ => .ite (calls_before (.call_zero rfl _) fun _ =>
    calls_before (.call_zero rfl _) fun _ => trivial) trivial) trivial
  all_goals
    refine Prog.Calls.mono (Still.calls (still_plain H E sl _ _ _ ?_ ?_ s) fun x h => ?_) (Nat.zero_le _)
    · trivial
    · intro _ _ _ _ e; cases e
    rcases x with x | x
    · cases x <;> first | rfl | exact h.elim
    · rfl
end GyreHelped.Links
