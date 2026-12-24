import Ml87.Glaze.JointTest.Proof.Close
import Ml87.Glaze.JointTest.Proof.FailsGame
import Ml87.Glaze.Common.Hardness
import Ml87.Common.MLDSA
import Ml87.Glaze.Common.KeyOnly.Proof.Swap
import Ml87.Glaze.Common.Ladder.Proof.ForgerySpec
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Common.Tools.Ring
import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.Norm
import Ml87.Glaze.Common.Regularity.Proof.Plan
import Ml87.Glaze.Common.Regularity.Proof.Ring
import Ml87.Glaze.Common.Regularity.Proof.MeanIdeal
import Ml87.Glaze.Common.Regularity.Proof.CellsBall
import Ml87.Glaze.Common.Tools.Verify
import Ml87.Glaze.Common.KeyOnly.Proof.Stages
import Ml87.Glaze.Common.KeyOnly.Proof.UnguardedSpec
import Ml87.Glaze.Common.KeyOnly.Proof.Top
import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Common.Hops.Proof.PassMeets
import Ml87.Glaze.Common.Ladder.Proof.Each
import Ml87.Glaze.Common.LowBits.Proof.Prog
import Ml87.Glaze.Common.Tools.Encoding
import Ml87.Glaze.Common.Regularity.Proof.CellsRound
import Ml87.Glaze.Common.KeyOnly.Proof.Unguarded
import Ml87.Glaze.Common.Ladder.Proof.Forgery
import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Tools.Prog
import Ml87.Glaze.Common.KeyOnly.Proof.Halves
import Ml87.Glaze.Common.Ladder.Proof.Law
import Ml87.Glaze.Common.KeyOnly.Proof.Wrap
import Ml87.Glaze.Common.KeyOnly.Proof.Varying
import Ml87.Glaze.Common.KeyOnly.Proof.HalvesSpec
-- A copy of `JointTest.Proof.Fails`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # An honest signer rarely fails to prove its score -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Test Units
open Finset hiding image
open scoped ENNReal
/-- On fresh values, some attempt ends in a set of states at most `N.a` times as often as one unit does. -/
theorem detached_le {T : Test} {good n} (meets : T.Meets good n) {N : Test.Counts} {κ k} (hk : good κ k) (o key ball) (E : T.Slot → Prop)
    {b : ℝ≥0∞} (one : ∀ u : Prog T.Act Act.Full Unit,
      mean (lawWith (T.realUnit κ k ball) u none) (fun r => ind (∃ z, r.2 = some z ∧ E z)) ≤ b)
    {β : Type} (D : Prog T.Call (Shown (T.signer κ o N key)) β) :
    mean (lawWith (detached (T.signer κ o N key) (caps n N) ball k) D ((fun _ => none, 0), 0))
      (fun r => ind (∃ a z, r.2.1.1 a = some z ∧ E z)) ≤ N.a * b := by
  have many := some_ends (T.router N k.pub) (fun x s => (T.realUnit κ k ball x s).map fun r => (r.1.1, r.2)) 0 none (fun _ => True)
    (fun s => ∃ z, s = some z ∧ E z) (ε := b) (fun u => by
      refine le_trans (le_of_eq ?_) (one (u.via fun x => Prod.fst <$> call (R := Act.Full) x))
      simp only [lawWith_via, Common.lawWith_map, Common.lawWith_call]) D
  rw [Fintype.card_fin] at many
  refine le_trans ?_ ((congrArg (mean · _) (detached_eq N meets hk o key ball D)).trans_le many)
  refine le_trans (mean_ind_mono _ ?_) (Eq.ge (mean_map ..))
  rintro r hr ⟨a, z, e, hz⟩
  refine ⟨⟨a, lt_of_not_ge fun far => ?_⟩, z, e, hz⟩
  refine nomatch (lawWith_inv (Inv := fun s => s.1.1 a = none) (fun x s h r hr => ?_) D rfl r hr).symm.trans e
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_leaves (step_stays h (.inl far)) _ r' hr'
theorem failsAtPick : FailsAtPick := by
  intro T good n N deal α A q m ε meets calls hε fails
  have hk : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have pos : 0 ≤ freshTerm n N q m := by unfold freshTerm; positivity
  rw [add_assoc]
  refine reaches_le (by positivity) fun κ k h => ?_
  refine (state_le (F := T.signer κ (T.seen κ) N (pure k)) (C := caps n N) (fun s => ∃ a z, s.1 a = some z ∧ z.FailedAtPick) k
    (fresh N meets _ _ _) h (div_nonneg hk (by positivity)) (light N _ _ _).step _ (calls _).1 (calls _).2 fun ball β D =>
      detached_le meets h _ _ ball _ (real_pick meets h ball (fails κ k h)) D).trans ?_
  rw [ENNReal.ofReal_add pos (by positivity), add_comm, mul_assoc (N.a : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg N.a),
    ENNReal.ofReal_natCast]
  refine add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _
  simp only [freshTerm, caps, mul_div_assoc]
  push_cast
  gcongr
  have : (0 : ℝ) ≤ N.L := Nat.cast_nonneg _
  linarith
end JointTest.Proof
