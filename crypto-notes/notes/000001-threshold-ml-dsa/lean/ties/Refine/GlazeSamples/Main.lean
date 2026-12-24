import Refine.GlazeSamples.Statement
import Refine.GlazeSamples.Proof.Wide
import Refine.GlazeSamples.Proof.Quintic
import Refine.GlazeSamples.Proof.Params
import Refine.GlazeSamples.Proof.Vector
import Refine.GlazeSamples.Proof.Bytes
import Refine.GlazeSamples.Proof.Tags
import Refine.GlazeSamples.Proof.Honest
import Refine.GlazeSamples.Proof.Load
import Refine.GlazeSamples.Proof.Shape
import Refine.GlazeSamples.Proof.Share
import Refine.GlazeSamples.Proof.Plan
import Refine.GlazeSamples.Proof.Leaves
import Refine.GlazeSamples.Proof.Tie
import Refine.GlazeSamples.Proof.Inner
import Refine.GlazeSamples.Proof.Columns
import Refine.GlazeSamples.Proof.Beside
import Refine.GlazeSamples.Proof.Transfers
import Refine.GlazeSamples.Proof.Transfers.Honest
import Refine.GlazeSamples.Proof.Setup.Keys
import Refine.GlazeSamples.Proof.Setup.Desk
import Refine.GlazeSamples.Proof.Setup.Party
import Refine.GlazeSamples.Proof.Setup.Lattice
import Refine.GlazeSamples.Proof.Setup.Keys.Placed
import Refine.GlazeSamples.Proof.Setup.Opens
import Refine.GlazeSamples.Proof.Setup.Joins
import Refine.GlazeSamples.Proof.Setup.Loads
import Refine.GlazeSamples.Proof.Values
import Refine.GlazeSamples.Proof.Signed
import Refine.GlazeSamples.Proof.Weigh
import Refine.GlazeSamples.Proof.Proved
import Refine.GlazeSamples.Proof.Solves
import Refine.GlazeSamples.Proof.Witnessed
import Refine.GlazeSamples.Proof.Few
import Refine.GlazeSamples.Proof.Complete
import Refine.GlazeSamples.Proof.Pool
import Refine.GlazeLasting.Main
/-! # The claims hold -/
namespace Refine.GlazeSamples.Main
open GlazeLasting.Main (field streamed ringed)
open glaze_lasting_samples (Ext)
open Glaze (Words64)

theorem computed : Computed :=
  ⟨fun w => by obtain ⟨⟨_, -⟩, -⟩ := field; obtain ⟨-, -, _, -⟩ := streamed w; exact Wide.claim.1 w, Wide.claim.2, Quintic.claim, Params.claim⟩
theorem expanded : Expanded := ⟨fun w => by obtain ⟨_, -⟩ := streamed w; have := computed.1 w; exact Vector.claim, Vector.shaped⟩
theorem committed : Committed := ⟨fun w => have := computed.1 w; Packed.claim.1 w, Packed.claim.2⟩
theorem tagged : Tagged := ⟨fun w => by
  obtain ⟨⟨_, -⟩, -⟩ := field; have W := computed.1 w; have := W.onP; have := W.onQ
  exact ⟨Tags.claim.1 _ _ _ _, Tags.claim.1 _ _ _ _, Tags.claim.2.1⟩, Tags.claim.2.2⟩
theorem joined : Tags.Honest := Tags.honest
theorem multiplied : Multiplied := fun w => by
  obtain ⟨-, -, -, _, -⟩ := streamed w; have := computed.1 w; have := expanded.1 w
  exact ⟨Inner.claim w, Inner.Columns.claim w, Beside.claim w, Bits.holds⟩
theorem stored : Stored := ⟨fun w => by
  obtain ⟨⟨_, -⟩, -⟩ := field; obtain ⟨-, -, _, -⟩ := streamed w; obtain ⟨_, -⟩ := ringed w; exact ⟨Load.claim, Load.loads _⟩, Load.meaning⟩
theorem shaped : Shaped := Shape.claim
theorem shared : Shared := fun w => by obtain ⟨⟨_, -⟩, -⟩ := field; obtain ⟨-, -, _, _, -⟩ := streamed w; exact Share.claim w
theorem staged : Staged := Plan.claim
theorem grown : Grown := fun w => by obtain ⟨_, -⟩ := streamed w; have := computed.1 w; have := expanded.1 w; exact Leaves.claim
theorem tied : Tied := by
  intro X w
  obtain ⟨⟨A, -⟩, -⟩ := field; obtain ⟨-, -, _, _, -⟩ := streamed w; have W := computed.1 w; have := committed.1 w; have := (tagged.1 w).2.1
  exact ⟨@Tie.Tossed.claim _ w _ _, Tie.Weights.claim w, Tie.Ties.claim w, Tie.Tests.claim w⟩
theorem argued : Argued := fun w => by
  obtain ⟨-, -, _, _, -⟩ := streamed w; have := computed.1 w; have := computed.2.2.1; have := committed.1 w; obtain ⟨_, -, _⟩ := tagged.1 w; obtain ⟨_, _, -⟩ := multiplied w
  have v := Score.Values.claim w; have s := Score.Signed.claim w; have q := Score.Weigh.claim w
  exact ⟨v, s, q, Prover.claim w⟩
theorem solves : Score.Solves := Score.Passing.solves
theorem few : Score.Few := Score.Rare.few
theorem witnessed : Witnessed := ⟨Score.Meeting.witnessed, Score.Meeting.bounded⟩
theorem accepted : Accepted := Prover.Whole.complete
theorem transferred : Transferred := ⟨fun w => by
  obtain ⟨_, -, _, -⟩ := streamed w; obtain ⟨_, -, _, -⟩ := GlazeLasting.Main.planted w; exact Transfers.claim w _, Transfers.Fair.honest⟩
theorem keyed : Keyed := fun w => by
  obtain ⟨⟨_, -⟩, -⟩ := field; obtain ⟨-, -, _, _, -⟩ := streamed w; obtain ⟨_, -, _, -⟩ := GlazeLasting.Main.planted w
  have := transferred.1 w; have := computed.1 w; have := expanded.1 w; have := committed.1 w; have := (tagged.1 w).2.1; have := grown w
  have := Inner.claim w; have := Inner.Columns.claim w
  exact Keys.claim w _
theorem arranged : Arranged := ⟨Setup.Desk.claim.1, Setup.expands, fun w => by
  obtain ⟨⟨_, -⟩, -⟩ := field; have := computed.1 w; have := committed.1 w; obtain ⟨-, -, -, _⟩ := tied w; exact Setup.Desk.claim.2 w⟩
attribute [local irreducible] Tie.Tossed in
theorem formed : Formed := fun w => by
  obtain ⟨⟨_, -⟩, -⟩ := field; obtain ⟨-, -, _, -⟩ := streamed w; obtain ⟨_, -⟩ := GlazeLasting.Main.stepped w
  have := transferred.1 w; have := computed.1 w; have := committed.1 w; have := (tagged.1 w).2.2; have := shared w; have := keyed w
  obtain ⟨t, _, _, _⟩ := tied w
  exact Setup.Party.claim w _ _ t
theorem onLattice : Setup.OnLattice := Setup.OnLattice.claim formed arranged.2.2
theorem fitted : Fitted := ⟨⟨Keys.Fair.honest, Keys.Fair.passes, Keys.Places.placed⟩, Setup.Hand.opens, Setup.Loading.loads⟩
theorem framed : Framed := ⟨Setup.Meets.opening, Setup.Meets.replies, Setup.Meets.sends, Setup.Meets.closes⟩
theorem membered : Membered := Pool.members

end Refine.GlazeSamples.Main
