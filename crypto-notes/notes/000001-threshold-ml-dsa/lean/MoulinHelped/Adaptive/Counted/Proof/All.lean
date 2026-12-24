import MoulinHelped.Adaptive.Counted.Proof.TopEnd
import MoulinHelped.Adaptive.Counted.Proof.TopRows
import MoulinHelped.Adaptive.Counted.Proof.Aids
import MoulinHelped.Adaptive.Counted.Proof.Answer
import MoulinHelped.Adaptive.Counted.Proof.Bank
import MoulinHelped.Adaptive.Counted.Proof.Book
import MoulinHelped.Adaptive.Counted.Proof.Bottom
import MoulinHelped.Adaptive.Counted.Proof.DeltaPacked
import MoulinHelped.Adaptive.Counted.Proof.DeltaPlain
import MoulinHelped.Adaptive.Counted.Proof.Deposit
import MoulinHelped.Adaptive.Counted.Proof.Ending
import MoulinHelped.Adaptive.Counted.Proof.History
import MoulinHelped.Adaptive.Counted.Proof.Law
import MoulinHelped.Adaptive.Counted.Proof.Lower
import MoulinHelped.Adaptive.Counted.Proof.Moves
import MoulinHelped.Adaptive.Counted.Proof.Pads
import MoulinHelped.Adaptive.Counted.Proof.PadsRound
import MoulinHelped.Adaptive.Counted.Proof.Parse
import MoulinHelped.Adaptive.Counted.Proof.Patch
import MoulinHelped.Adaptive.Counted.Proof.PatchFalls
import MoulinHelped.Adaptive.Counted.Proof.Probe
import MoulinHelped.Adaptive.Counted.Proof.Round
import MoulinHelped.Adaptive.Counted.Proof.RoundClose
import MoulinHelped.Adaptive.Counted.Proof.RoundPatch
import MoulinHelped.Adaptive.Counted.Proof.Shift
import MoulinHelped.Adaptive.Counted.Proof.Short
import MoulinHelped.Adaptive.Counted.Proof.Show
import MoulinHelped.Adaptive.Counted.Proof.Steps
import MoulinHelped.Adaptive.Counted.Proof.TablesHolds
import MoulinHelped.Adaptive.Counted.Proof.TablesPass
import MoulinHelped.Adaptive.Counted.Proof.TablesRelate
import MoulinHelped.Adaptive.Counted.Proof.Without
/-! # The steps of the proof, put together -/
namespace MoulinHelped.Adaptive.Code
variable {G : Setup} (k : Kit G)

theorem steps : StepsCert k := stepsCert k (aided k) (moves k) (shorts (rounding k (closing k)))
  (falls k (patches k tables (deltaPlain k) (deltaPacked k) (shift k tables) (repadded tables (holdsAt k)) (passed k)
    (rerounded tables (holdsAt k) (passed k)) (relate k tables) (handOver k) (redeposit tables (holdsAt k))) (patchRounds k (closing k))
    (history k) (without k)) (ends k) (parses k) (shown k) banks
theorem claims : Counted.Numbers.Claims := ⟨fun G D x pre S h =>
  (programs (fun _ => steps) (fun _ => bookCert) (fun _ => lower) lent (fun _ => bottoms) (fun _ => probes) (fun _ => parses) Stored.sameLaw queries
    (by unfold More; decide +kernel) G D x pre S h).imp fun F f y A a =>
      ⟨(f y A a).1, (f y A a).2, bounded G x y _ _ F A pre S h.2.2.2.2.2.2 a (f y A a).2⟩, Counted.Numbers.rows⟩
end MoulinHelped.Adaptive.Code
