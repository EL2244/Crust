import MirroredPick.Proof.Forms
import MirroredPick.Proof.Tests
import MirroredPick.Proof.View
import MirroredPick.Proof.Residue
import MirroredPick.Proof.Folds
import MirroredPick.Proof.Carry
/-! # The mirrored pick and products by carries: the theorems -/
namespace MirroredPick.Main

theorem place : Place := MirroredPick.place
theorem table : Table := table_holds
theorem forms : Forms := forms_hold
theorem threshold : Threshold := MirroredPick.threshold
theorem masses : Masses := MirroredPick.masses
theorem order : Order := MirroredPick.order
theorem tests : Tests := tests_of forms_hold MirroredPick.place
theorem shown : Shown := shown_of forms_hold MirroredPick.place
theorem masks : Masks := masks_hold
theorem topParts : TopParts := MirroredPick.topParts
theorem simulated : Simulated := simulated_of shown
theorem moment : Moment := MirroredPick.moment
theorem residue : Residue := MirroredPick.residue
theorem trueVector : TrueVector := MirroredPick.trueVector
theorem falseVector : FalseVector := MirroredPick.falseVector
theorem falsePlace : FalsePlace := MirroredPick.falsePlace
theorem fold : Fold := MirroredPick.fold
theorem keys : Keys := MirroredPick.keys
theorem carry : Carry := carry_exact
theorem carryInFractions : CarryInFractions := carry_fractions

end MirroredPick.Main
