import Refine.Nunatak.Proof.Whole.Bounds
import Refine.Nunatak.Proof.Whole.Moves
import Refine.Nunatak.Proof.Whole.StartAsk
import Refine.Nunatak.Proof.Whole.StartOpen
import Refine.Nunatak.Proof.Whole.StartJoint
import Refine.Nunatak.Proof.Whole.Oracle
import Refine.Nunatak.Proof.Whole.StepAll
import Refine.Nunatak.Proof.Total.All
import Refine.Nunatak.Proof.Party.All
import Refine.Nunatak.Proof.Signer.Local
import Refine.Nunatak.Proof.Signer.Takes
/-! # The claims of Statement.Whole, from the claims on the parts -/
namespace Refine.Nunatak.Whole

theorem moves_of (P : Parts) : Moves := fun W _ F => ⟨fun
  | .begin .. => matched_begin P W F _ _
  | .ask .. => matched_ask P W F _ _
  | .deal .. => matched_deal P W F _ _ _
  | .dealt .. => matched_dealt P W F _ _
  | .join .. => matched_join P W F _ _ _
  | .exchange .. => matched_exchange P W F _ _
  | .step _ => matched_step P W _
  | .oracle z => matched_oracle z
  | .hash y => matched_hash y, joint_start P W F⟩
theorem parts : Parts :=
  ⟨Nunatak.parties, Engine.dealt, Engine.Exchange.signs, Engine.Exchange.stays, Engine.Exchange.begun, Engine.Exchange.wired, totals⟩
theorem moves : Moves := moves_of parts
theorem simulates : Simulates := simulates_of parts moves
theorem carried : Carried := carried_of moves
theorem reduced : Reduced := (bounds_of carried).1
theorem reducedKmac : ReducedKmac := (bounds_of carried).2.1
theorem secure : Secure := (bounds_of carried).2.2

end Refine.Nunatak.Whole
