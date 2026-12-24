import MoulinCores.Proof.Moment.Product
import MoulinCores.Proof.Table.Tilt

/-! # Lemma 4 from the bound at one place -/
namespace MoulinCores.Moment

theorem tableBounds_of (h : OnePlace) : TableBounds :=
  tableBounds_of_parts h (fun _ _ hk hν => tiltTotal_near hk hν) (fun _ _ hk hν => lack_le hk hν) fun _ _ hk hν => far_le hk hν

end MoulinCores.Moment
