import Refine.ChainLocked.Proof.Held.Hold
import Refine.ChainLocked.Proof.Held.Plain
import Refine.ChainLocked.Proof.Forms
import Refine.ChainLocked.Proof.Notes
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest quorum)
open Refine.Chain (dig toProposal SignedBy encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be)
open Refine.RangeKeys (Wide)
open Refine.Maps Holder

theorem holds [Lock] (S O R) : Holds S O R := by
  intro X hX K x hx
  have U : Under X.toFreshet O x.session.val.setting (scopeOf K x).s := ⟨hX.wide, hX.locks, hx.1.setting⟩
  refine ⟨state_new _ rfl, fun y e hy he => ⟨again_spec y e hy he, knows_spec y hy, ?_⟩⟩
  intro κ i keys sign p head k hk hc hv hp hh
  have G : Ground X S O K x i keys sign := ⟨forms, reads, U, hx, hk⟩
  exact ⟨hold_spec G y hy e he p head k hc hv hp hh, passed_spec G y hy e he p head k hc hv hp hh⟩

end Refine.ChainLocked
