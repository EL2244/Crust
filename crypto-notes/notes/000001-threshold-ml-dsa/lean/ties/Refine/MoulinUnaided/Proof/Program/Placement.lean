import Refine.MoulinUnaided.Proof.Program.PlaceKinds
/-! # src/placement.rs: the placement is the model's -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable [Ext]

theorem placement_batch {nb : ℕ} {n : Usize} (h1 : 1 ≤ nb) (h8 : nb ≤ 8) (hn : n.val = 4 * nb) :
    placement.Placement.batch n ⦃ pl => PlacementIs (.batch nb) pl ⦄ := Pl.batch_spec h1 h8 hn
theorem placement_keygen : placement.Placement.keygen .Fips204 ⦃ pl => PlacementIs .keygen pl ⦄ := Pl.keygen_spec
theorem placement_reshare : placement.Placement.reshare ⦃ pl => PlacementIs .reshare pl ⦄ := Pl.reshare_spec
end Refine.MoulinUnaided.Prog
