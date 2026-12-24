import Model.AS.VLiftA
import Model.AB.FlatA
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist E2E.AL E2E.AD

theorem partE : StE := fun E nC cap _ W T =>
  Rat.le_trans (hopES .one E cap W T) (Rat.add_le_add_right.2
    (AB.flat_gen AB.theX .one E nC cap 0 (fun a h v => ind (decide (W a h v))) (fun _ _ _ => ind_nonneg _) T))

end E2E.AS
