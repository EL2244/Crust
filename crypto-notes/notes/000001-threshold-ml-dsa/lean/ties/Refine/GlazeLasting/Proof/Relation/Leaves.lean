import Refine.GlazeLasting.Proof.Relation.Masks
import Refine.GlazeLasting.Proof.Relation.Tossing
import Refine.GlazeLasting.Proof.Relation.Plain
import Refine.GlazeLasting.Proof.Relation.Tossed
/-! # The calls that run no argument -/
noncomputable section
namespace Refine.GlazeLasting.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open glaze_proof.field (Fp)
open Glaze.Argument hiding bits Checks climb combined digest Digest distinct entry HashersIs laterPlaces layer LayoutIs leafDigest leafPlaces leafValues offsets Opens part Placed point SetupIs Shaped ShapeIs turned verify
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Rel Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

theorem leaves_claim : LeavesClaim := fun w64 => {
  inRange := Prover.in_range_spec
  leaves := fun t b first x hf hx => by
    cases t
    · exact Prover.leaves_runs (plain_lay plain_is) b first x hf hx
    · exact Prover.leaves_runs (tossed_lay tossed_is) b first x hf hx
  coefficients := coefficients_runs
  positions := positions_spec w64 }

end Refine.GlazeLasting.Rel
