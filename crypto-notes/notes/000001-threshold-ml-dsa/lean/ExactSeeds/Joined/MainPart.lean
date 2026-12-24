import ExactSeeds.MainGated
import ExactSeeds.Joined.Played
import ExactSeeds.Joined.Proof.Part
import ExactSeeds.Joined.Proof.TurnsTop
import ExactSeeds.Joined.Witness.PartWhole
/-! # The claims on honest runs within the cap on runs -/
namespace ExactSeeds.Joined
open Common

theorem signs_part : SignsPart := Proof.signsPart
theorem accepted_part : AcceptedPart := Proof.acceptedPart
theorem releases_part : ReleasesPart := Proof.releasesPart
theorem signs_part_beside : SignsPartBeside := Proof.signsPartBeside
theorem over_cap : OverCap := Proof.overCap
theorem signs_in_turn : SignsInTurn := Proof.signsInTurn
theorem can_sign_part : CanSignPart := Witness.canSignPart_of signs_part gated_rate
theorem can_sign_part_beside : CanSignPartBeside := Witness.canSignPartBeside_of signs_part_beside gated_rate
theorem can_sign_in_turn : CanSignInTurn := Witness.canSignInTurn_of signs_in_turn gated_rate
theorem key_signs_part : KeySignsPart := Witness.keySignsPart_of signs_in_turn gated_rate
theorem whole_signs_part : WholeSignsPart := Witness.wholeSignsPart_of signs_in_turn gated_rate transfers
theorem whole_issues_part : WholeIssuesPart := Witness.wholeIssuesPart_of signs_in_turn gated_rate transfers
/-- **Control: the run on the whole batch does not pass at the cap.** On the set-up among nine holders with the cap 16, the session that names
all 32 attempts and gates in one run gives no signature, for each hash, matrix, key and message. -/
theorem whole_refused (plus : SeedEngine.Sets (Fin 9) 4) (msg : Bytes) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) :
    let x := Witness.atCap ∅ plus (Finset.empty_subset _) a.2 msg
    (Witness.Cap.setup 16 (Witness.setup true ∅ plus (Finset.empty_subset _) a.2)).AtCap a.2 ∅ ∧ x.Takes ∅ 32 16 16 ∧ x.y.r.gates = 32 ∧
      x.delivers H ∅ a s = 0 :=
  ⟨Witness.setup_atCap .., Witness.atCap_takes _ _ _ _ _ (by decide) le_rfl le_rfl, (Witness.whole_refused_of over_cap plus msg H a s).2⟩
end ExactSeeds.Joined
