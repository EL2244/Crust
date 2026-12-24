import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Core.Game
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Shared.Games.Roster.Core.Seeds
open Classical Finset Function Common
variable (a b : Rho)

theorem map_unif {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B] (f : A →+ B) (hf : Surjective f) :
    (unif A).map f = unif B := by
  have same (b : B) : (unif A).map f b = (unif A).map f 0 := by
    obtain ⟨a, rfl⟩ := hf b
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [← (Equiv.addRight a).tsum_eq]
    refine tsum_congr fun x => if_congr ?_ rfl rfl
    simp [eq_comm]
  ext b
  have one := ((unif A).map f).tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl fun x _ => same x, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm] at one
  rw [same, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left one

end Shared.Games.Roster.Core.Seeds
