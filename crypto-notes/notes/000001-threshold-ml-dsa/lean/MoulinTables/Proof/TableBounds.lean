import MoulinTables.Proof.Moment.Whole
import MoulinTables.Proof.Table.Join

/-! # Lemma 6, for each shift -/
namespace MoulinTables

theorem tableBounds : TableBounds := Moment.tableBounds_of Moment.allPlaces

end MoulinTables
