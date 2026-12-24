import Refine.Glaze.Statement
import Refine.Glaze.Proof.Session
import Refine.Glaze.Proof.Once
import Refine.Glaze.Proof.Spent
import Refine.Glaze.Proof.Apart
import Refine.Glaze.Proof.Behind
import Refine.Glaze.Proof.Releases
import Refine.Glaze.Proof.Totals
import Refine.Glaze.Proof.Centred
import Refine.Glaze.Proof.Check
import Refine.Glaze.Proof.Steer
import Refine.Glaze.Proof.Rotation
import Refine.Glaze.Proof.Normal
import Refine.Glaze.Proof.Comb
import Refine.Glaze.Proof.Gates
import Refine.Glaze.Proof.Honest
import Refine.Glaze.Proof.JoinedListed
import Refine.Glaze.Proof.KeyCheck
import Refine.Glaze.Proof.Listed.Load
import Refine.Glaze.Proof.Pins
import Refine.Glaze.Proof.Pins.Shells
import Refine.Glaze.Proof.Errors
import Refine.Glaze.Proof.Tables.Ends
import Refine.Glaze.Proof.Tables.Masses
import Refine.Glaze.Proof.Tables.Sharp
import Refine.Glaze.Proof.Nonce
import Refine.Glaze.Proof.Nonce.Near
import Refine.Glaze.Proof.Parts.Latent
import Refine.Glaze.Proof.Parts.Rows
import Refine.Glaze.Proof.Parts.Score
import Refine.Glaze.Proof.Parts.Units
import Refine.Glaze.Proof.Wide
import Refine.Glaze.Proof.Start.Code
import Refine.Glaze.Proof.Start.Sharp
/-! # The tops of the tie of glaze -/
namespace Refine.Glaze
theorem session : Calls := ⟨refines, sums, combines, accepted⟩
theorem rules : Rules :=
  ⟨once, spent, tossed, behind, apart, releases, labels, totals, ownPair, macCheck, offsets, cancels⟩
theorem gates : Gates.Claim := Gates.claim
theorem honest : Honest := ⟨completes, codeCompletes⟩
theorem steering : Steering := ⟨steers, picks, admitted, weighs, publics, signs⟩
theorem installing : Centred.Claim := Centred.claim
theorem rotations : Rotations := ⟨expands, applies, rounds, stretches⟩
theorem sampling : Sampling :=
  ⟨normals, fixes, directs, shells, drawsLatent, Nonce.makes, Nonce.builds, Nonce.yields, Nonce.near,
    Nonce.asModel, Nonce.weighted, Nonce.fills, Nonce.joins⟩
theorem scoring : Scoring := ⟨pads, padsAsModel, dithers, inUnits⟩
theorem precision : Errors.Claim := Errors.claim
theorem numbers : Numbers := ⟨tabled, rowsHold, shelled, combs⟩
theorem numbered : Wide.Claim := Wide.claim
theorem tablesHold : Tables := ⟨masses, seriesNear, sharp, ends, asRime⟩
theorem ownParts : Joined ∧ AtRows := ⟨joined, atRows⟩
theorem listedParts : JoinedListed ∧ Tagged := ⟨joinedListed, tagged⟩
theorem keyCheck : KeyCheck.Claim := KeyCheck.claim
theorem listedCheck : Listed.Claim := Listed.claim
theorem starts : Start.Claim := ⟨Start.computes, Start.sharp⟩
end Refine.Glaze
