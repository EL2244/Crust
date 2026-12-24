import Flurry.Proof.Base.RingLaw
import Common.Tools.Ring
import Common.Tools.RingRot
import Common.Tools.Challenge
import Common.Tools.Norm
import Common.MLDSA
import Common.Basic
import Common.Oracle
import Common.Dist

/-! # The facts on the ring and on short vectors, gathered -/

noncomputable section
open Common
namespace Flurry
open Flurry.Ring

theorem ringFacts : RingFacts :=
  ⟨app_scale, fun _ => modq_scale, fun _ _ _ => scale_comm, fun _ _ _ => scale_add,
    fun _ _ _ g v => ⟨rot_rot_neg g v, rot_neg_rot g v⟩,
    fun g n => ⟨Negacyclic.shiftE g n, Negacyclic.flip g n, Negacyclic.shiftE_divNat g, fun _ _ v i => Negacyclic.rot_apply g v i⟩⟩

theorem shortFacts : ShortFacts :=
  ⟨sampleInBall_trit, sampleInBall_count, fun _ o _ _ h => size_scale_challenge o h, fun _ u v => ⟨size_add u v, size_neg u⟩,
    fun n w v _ hv => box_short n w v hv⟩

end Flurry
