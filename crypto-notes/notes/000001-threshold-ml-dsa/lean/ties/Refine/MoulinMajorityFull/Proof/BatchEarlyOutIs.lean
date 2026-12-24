import Refine.MoulinMajorityFull.Proof.BatchPlan
import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.OnlineIs
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.QuorumLoops
import Rust.MoulinMajorityFull.Types.Batch
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

structure OutputsIs (t : MoulinMajority.Task G) (i : Party G) (outs : batch.Outputs) (out : Outputs Affine) (r : Broadcast G) (word : Vals)
    (dz : ℕ → ℕ → Fq) (own : Option (PartyState G)) : Prop where
  attempts : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
    ∃ x, out.revealed τ.val = some x ∧ Audit.Tab IsP shown.val 2816 x ∧
      Audit.Tab IsQ tr.image.val 1536 (fun j => (word (1536 * τ.val + j)).2) ∧
      Audit.Tab IsQ tr.z.val (if own.isSome then 0 else 1280) (dz τ.val) ∧
      ∀ o, own = some o → Online.PointsIs tr τ.val ((keptOf t out r).out i o)
  rising : (outs.attempts.val.map fun e => (e.map (·.1.val)).getD 0).Pairwise (· < ·)
  cover : ∀ τ, (out.revealed τ).isSome → ∃ k, ∃ hk : k < outs.attempts.val.length, (outs.attempts.val[k]).map (·.1.val) = some τ
  past : ∀ τ, t.attempts ≤ τ → out.revealed τ = none
  m : ∀ o, own = some o → Audit.Tab IsP outs.m.val 2816 fun k => ((keptOf t out r).out i o .keyMask k).1
  mCoordinator : own = none → outs.m.val = []

end Refine.MoulinMajorityFull.Batch
