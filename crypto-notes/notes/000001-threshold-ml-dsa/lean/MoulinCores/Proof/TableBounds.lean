import MoulinCores.Proof.Moment.One
import MoulinCores.Proof.Moment.ProductAux

/-! # Lemma 4 -/
namespace MoulinCores

theorem tableBounds : TableBounds := Moment.tableBounds_of Moment.onePlace

end MoulinCores
