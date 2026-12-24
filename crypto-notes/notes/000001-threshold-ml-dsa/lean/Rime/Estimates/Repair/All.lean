import Rime.Estimates.Repair.Proof.Costs.All
import Rime.Estimates.Repair.Proof.End.All
import Rime.Estimates.Repair.Proof.Game.Byte
import Rime.Estimates.Repair.Proof.Recorded.WitTop
import Rime.Estimates.Repair.Proof.Stock.Purpose
import Rime.Estimates.Repair.Witness.Controls.All
import Rime.Estimates.Repair.Witness.Game.Base
/-! # Suites 7 and 11: all claims of the proof, with their witnesses

Rime/Estimates/Statement.lean is the place to start, and it gives the problems, the premises and the limits. This
module joins what the proof holds: the bounds in the inner game of Model.Protocol and in the game of Model.Game, on
typed oracles, on SHAKE256 as one function on bytes and with SHAKE128 under ExpandA, on two routes through key
generation, and for a signer with checks against faults. -/
open Rime.End Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Costs Rime.Estimates.Repair.Recorded
namespace Rime.Estimates.Repair
/-- At all caps on repairs: the bounds on typed oracles with their rows and numbers, on both routes and with both ends;
the same for the signer with checks against faults; the counts of calls by kinds of moves; the bounds on bytes; and
the bounds for the game with the specification's checks. Then the three tools of this form, the two steps to key-only
forgery, and the purpose of estimates. -/
def Proved : Prop := (∀ [Caps], (Bound.Claims ∧ Num.Claims ∧ Sized Bound.tested ∧ Digested ∧ Recorded.Claims ∧ End.Claims) ∧
  (Strict.Claims ∧ Strict.Through Bound.digested ∧ Strict.Sized Bound.tested ∧ Strict.Sized Bound.digested) ∧
  (Costs.Claims ∧ Asked ∧ OneClaims ∧ Costs.Through Bound.digested ∧ OneThrough Bound.digested) ∧
  Whole.Claims ∧ Wide.Claims ∧ Join.Claims ∧ Join.Digested ∧ Plain.Claims ∧ Plain.Bytes.Claims) ∧ Covered ∧ Places ∧ Outlasts ∧
  Keys ∧ Hides ∧ Purposes
/-- The witnesses and controls of each part. -/
def Witnessed : Prop := ∀ [Caps], (Met ∧ Idle Bound.tested ∧ Recorded.Witnessed) ∧ (Live.Claims ∧ Control.Claims) ∧
  (Strict.Wit.Claims ∧ Strict.Idle Bound.tested ∧ Strict.Idle Bound.digested) ∧ Wide.Witnessed ∧ Join.Runs ∧ Plain.Witnessed ∧
  End.Witnessed
/-- The bounds on forgery with keys from seeds and repair (suites 7 and 11), for classical and quantum adversaries, on
typed oracles and on bytes, with witnesses and controls. The games are inner games, identity keys enter by the game
with named rnd, and the rows name the distinguisher of ML-KEM-1024 that draws one seed for each run up to the cap in
its first step. -/
theorem proved_and_witnessed : Proved ∧ Witnessed :=
  ⟨⟨fun {M} => have j := @Join.proved M
    ⟨⟨Bound.all.1, Bound.all.2.2.1, Bound.all.2.2.2.1, digest_claims, Recorded.claims, End.claims⟩,
      ⟨Strict.claims, Strict.digest_claims, Strict.all.2.2.1,
        Strict.sized (fun _ _ => (by norm_num : 2 ≤ 8)) cheap_digested Strict.digest_claims.2.2.1⟩,
      ⟨Costs.all.1, Costs.all.2.1, Costs.all.2.2, Costs.digested.1, Costs.digested.2⟩, j.1, j.2.1, j.2.2.2.1, j.2.2.2.2.2,
        Plain.claims, Plain.Bytes.claims⟩,
    covered, places, outlasts, End.keys, hides, purposes⟩,
  fun {M} => have j := @Join.proved M
    ⟨⟨Bound.all.2.1, Bound.all.2.2.2.2, witnessed⟩, ⟨witnesses.1, witnesses.2.1⟩,
      ⟨Strict.Wit.claims, Strict.all.2.2.2, Strict.idle quiet_digested⟩, j.2.2.1, j.2.2.2.2.1, Plain.witnessed, End.witnessed⟩⟩
end Rime.Estimates.Repair
