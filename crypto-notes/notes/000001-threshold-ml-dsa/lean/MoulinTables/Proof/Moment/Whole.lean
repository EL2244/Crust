import MoulinTables.Proof.Moment.Places
import MoulinTables.Proof.Moment.Exp
import MoulinTables.Proof.Moment.Taylor
import MoulinTables.Proof.Moment.Cells
import MoulinTables.Proof.Table.Masses

/-! # The bound at one place, with no premise -/
namespace MoulinTables.Moment

theorem allPlaces : Places := places expSound (runSound expSound phiSound (modelSound weightSound)) masses

end MoulinTables.Moment
