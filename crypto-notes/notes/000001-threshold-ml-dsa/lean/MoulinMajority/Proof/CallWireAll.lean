import MoulinMajority.Proof.CallShutAll
import MoulinMajority.Proof.CallWireReply
import MoulinMajority.Proof.CallWireStart
import MoulinMajority.Proof.LinkKept
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Linking.Keep.Act

theorem walks : Walks := fun G k g ok => ⟨fun _ _ => inv_init, fun x s σ i e => by
  cases x with
  | ora z => exact runs_idle i trivial fun _ _ i => i
  | fn f =>
    cases f with
    | g w y =>
      refine Runs.bind (runs_idle i trivial fun z σ' i' => ?_)
      split_ifs
      exacts [runs_idle i' trivial fun _ _ i => i, i']
    | hash y => exact runs_idle i trivial fun _ _ i => i
    | prf key w y => exact runs_idle i trivial fun _ _ i => i
  | committee ρ data => exact runs_of (ok_roster ok i ρ data) e
  | outside h ct y a b lo hi => exact runs_of (ok_outsideAct Keep.facts ok i h ct y a b lo hi) e
  | start j data => exact runs_of (ok_opening Keep.facts ok i j data) e
  | reply c common own => exact runs_of (ok_replyAct Keep.facts ok i c common own) e
  | abort c => exact runs_of (ok_stop i c) e
  | sign c data => exact runs_of (ok_wave Keep.facts ok i c data) e
  | hedge y n => exact runs_of (ok_hedge i y n) e
  | refused c o => exact runs_of (ok_refused i c o) e⟩
theorem goods : Goods := goods_of walks shutStep
theorem frames : Frames := frames_of shutStep
theorem starts : Starts := starts_of shutStep vaulted
theorem replies : Replies := replies_of shutStep vaulted
end MoulinMajority.ByteBlame.Road
