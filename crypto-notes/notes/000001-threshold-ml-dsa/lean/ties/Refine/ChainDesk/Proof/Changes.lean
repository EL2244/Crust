import Refine.ChainDesk.Proof.ChangesReply
/-! # The calls that change the shelf -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls maxPart partOf)
open Refine.ChainBoard.Proof (deref ret)
open Refine.Seed (dig SetupOk)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {s : desk.shelf.Shelf P}

theorem changes (w : Words64) (hH : CallsAre H) (hP : Peers c o) : Changes H c o :=
  ⟨shelf_new, fun _ _ g hm => ⟨grant_spec w hP g hm.2.1,
    close_spec w hP g hm,
    put_spec g, fragment_spec g, vote_spec w hP g hm.2.1, unbundled_spec g,
    fun x hx => ⟨finalized_spec w hP g hm x hx, reply_spec w hH g x hx⟩⟩, run_spec w hH, closed_due⟩
end Refine.ChainDesk
