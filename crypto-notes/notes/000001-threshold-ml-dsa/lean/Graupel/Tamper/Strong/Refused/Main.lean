import Graupel.Tamper.Strong.Refused.Proof
/-! # The top theorems by points after a change, with commands to reshare made void -/
namespace Graupel.Tamper.Strong.Refused
theorem by_points : Unforgeable := Proof.carried by_points_after_tampering
theorem by_points_in_clear : InClear := Proof.carried by_points_in_clear_after_tampering
theorem by_points_answered : ByAnswers := Proof.carried by_points_answered_after_tampering
theorem carries : Carries := Proof.carries
end Graupel.Tamper.Strong.Refused
