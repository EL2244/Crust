import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.BridgeAll
import MoulinMajority.Proof.AllKeys.TiltStep
open Common.Hop Moulin.Proof
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Function Shared.Games Common Moulin.Proof Moulin.Proof.Trees MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Constants TheoremG Mixes)

namespace Tilt
variable {C : Caps} {L : Constants} (cls : Moulin.Proof.Class) (m : Moulin.Proof.Class → Chain.Mode)
def played (C : Caps) (w : Bool) (B : Inner) : P Bool :=
  play (pure ((), [], fun _ => none)) (reply C (update m cls (Trees.mode w))) ending B
theorem played_fixed (g : Bytes → Out) (w : Bool) (B : Inner) : fixed g (played cls m C w B) true =
    val (answers C g cls m w) (fun o σ => fixed g (ending o σ) true) (B ()) ([], fun _ => none) :=
  fixed_run ..
theorem played_tilted (TG : TheoremG L) (mixes : Mixes) (B : Inner) (g : Bytes → Out) :
    fixed g (played cls m C true B) true ≤ tilted C L (fixed g (played cls m C false B) true) := by
  obtain ⟨Smax, c, c', concl⟩ := pooled_concl TG mixes cls
  have := prog_bound (A := actions cls Smax) (w := true) (w' := false) (h := answers C g cls m) (fill := fillAll cls)
    (fin := fun o σ => fixed g (ending o σ) true) (Inv := fun σ => Pool cls C.opens σ.1) source_even rfl concl c c'
    (fun _ _ _ => Pool.cap) (fun x σ K U => sorted (fun | true => c | false => c') x σ)
    (fun o σ => ⟨fixed g (ending o σ), fun ξ => by rw [ending_fill]⟩) (B ()) (t := ([], fun _ => none)) pool_start default
  rw [show (((512 : ℕ) : ℝ) - 1) / (512 : ℕ) = 511 / 512 by norm_num, Nat.cast_ofNat (R := ℝ)] at this
  rw [played_fixed, played_fixed]
  exact this
end Tilt

open MoulinMajority.AllKeys.Tilt in
theorem tilts : Tilts := fun C L B cls m TG mixes _ => by
  have h := tilted_real TG (PMF.apply_ne_top _ _) (lazy_power (by norm_num) (by norm_num) (fun _ : Bytes => unif Out)
    (played_tilted (C := C) cls m TG mixes B))
  exact ((chance_on ..).trans_le h).trans_eq (congrArg (tilt C L) (chance_on ..).symm)
end MoulinMajority.AllKeys
