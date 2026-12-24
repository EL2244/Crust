import MoulinMajority.Adaptive.Counted.Proof.TopEnd
import MoulinMajority.Adaptive.Counted.Proof.TopRows
import MoulinMajority.Adaptive.Counted.Proof.Aids
import MoulinMajority.Adaptive.Counted.Proof.Answer
import MoulinMajority.Adaptive.Counted.Proof.Bank
import MoulinMajority.Adaptive.Counted.Proof.Book
import MoulinMajority.Adaptive.Counted.Proof.Bottom
import MoulinMajority.Adaptive.Counted.Proof.DeltaPacked
import MoulinMajority.Adaptive.Counted.Proof.DeltaPlain
import MoulinMajority.Adaptive.Counted.Proof.Ending
import MoulinMajority.Adaptive.Counted.Proof.History
import MoulinMajority.Adaptive.Counted.Proof.Law
import MoulinMajority.Adaptive.Counted.Proof.Lower
import MoulinMajority.Adaptive.Counted.Proof.Moves
import MoulinMajority.Adaptive.Counted.Proof.Pads
import MoulinMajority.Adaptive.Counted.Proof.PadsRound
import MoulinMajority.Adaptive.Counted.Proof.Parse
import MoulinMajority.Adaptive.Counted.Proof.Patch
import MoulinMajority.Adaptive.Counted.Proof.PatchFalls
import MoulinMajority.Adaptive.Counted.Proof.Probe
import MoulinMajority.Adaptive.Counted.Proof.Shift
import MoulinMajority.Adaptive.Counted.Proof.Show
import MoulinMajority.Adaptive.Counted.Proof.Steps
import MoulinMajority.Adaptive.Counted.Proof.Tables
import MoulinMajority.Adaptive.Counted.Proof.TablesHolds
import MoulinMajority.Adaptive.Counted.Proof.TablesPass
import MoulinMajority.Adaptive.Counted.Proof.TablesRelate
import MoulinMajority.Adaptive.Counted.Proof.Without
/-! # The steps of the proof, put together -/
namespace MoulinMajority.Adaptive.Code
variable {G : Setup} (k : Kit G)

theorem steps : StepsCert k := stepsCert k (aided k) (moves k) (falls k (patches k (deltaPlain k) (deltaPacked k) (shift k tables)
  (repadded tables (holds k)) (passed k) (rerounded tables (holds k) (passed k)) (relate k tables) (handOver k)) (history k) (without k))
  (ends k) (parses k) (shown k) banks
theorem claims : Counted.Numbers.Claims := ⟨fun G D x pre S h =>
  (programs (fun _ => steps) (fun _ => bookCert) (fun _ => lower) lent (fun _ => bottoms) (fun _ => probes) (fun _ => parses) Stored.sameLaw queries
    (by unfold More; decide +kernel) G D x pre S h).imp fun F f y A a =>
      ⟨(f y A a).1, (f y A a).2, bounded G x y _ _ F A pre S h.2.2.2.2.2.2 a (f y A a).2⟩, Counted.Numbers.rows⟩
end MoulinMajority.Adaptive.Code
