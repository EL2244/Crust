import Rust.MoulinMajorityFull.Types.CoordinatorInbound
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Plan
import Rust.Std.SpecFuns
/-! # The models of Channel and Flag in coordinator/channel.rs

A channel is what the coordinator's steps hold of the world. The steps are replayed, as a party's run is: past holds
the inbound rounds that wait to be taken, and a trade that finds none notes its outbound round and stops the channel.
The translated steps then get NoRun from the trade, which Rust's trade never gives, and a stopped channel drops
whatever they leave as they unwind. left holds the findings that the steps have left, and taken counts the trades that
found an answer, which no code reads. A flag is a value, so share gives a copy, and a signing session that raises its
copy does not raise the batch's, and no holder finds its flag raised by another. The model is true of callers that do
none of the following.
- They open a session of a batch, or hand it a first complaint, after one of its sessions has failed. Rust gives NoRun.
- They call a live session after its batch or another session has failed. Rust gives NoRun or an empty finding.
After a failed session attempts_left gives 0 in Rust and the count here, and no claim reads it. -/
open Aeneas Aeneas.Std Result

/-- The coordinator's side of the exchange. -/
structure moulin_majority_full.coordinator.channel.Channel where
  (past : List Inbound) (out : Option Outbound := none) (left : List plan.Finding := [])
  (taken : Nat := 0) (stopped : Bool := false)
/-- Whether a signing session of a batch has failed. -/
structure moulin_majority_full.coordinator.channel.Flag where (up : Bool)
namespace moulin_majority_full.coordinator.channel
def Channel.trade (d : channel.Channel) (b : Outbound) : Result (core.result.Result Inbound End × channel.Channel) :=
  if d.stopped then ok (.Err .NoRun, d) else match d.past with
  | c :: rest => ok (.Ok c, { d with past := rest, taken := d.taken + 1 })
  | [] => ok (.Err .NoRun, { d with out := some b, stopped := true })
def Channel.leave (d : channel.Channel) (y : plan.Finding) : Result channel.Channel := ok (if d.stopped then d else { d with left := d.left ++ [y] })
def Flag.new : Result channel.Flag := ok ⟨false⟩
def Flag.raise (_ : channel.Flag) : Result channel.Flag := ok ⟨true⟩
def Flag.raised (f : channel.Flag) : Result Bool := ok f.up
/-- Whether another holder raised the flag first. -/
def Flag.raised_apart (_ : channel.Flag) : Result Bool := ok false
def Flag.share (f : channel.Flag) : Result channel.Flag := ok f
end moulin_majority_full.coordinator.channel
