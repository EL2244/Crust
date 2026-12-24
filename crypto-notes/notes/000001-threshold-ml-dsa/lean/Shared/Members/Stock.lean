import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Games.Bridge.Spec
import Shared.Games.Bridge.StockSpec
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common
noncomputable section
namespace Shared.Games.Roster.Stock
open Classical Finset Function

theorem verify_calls (pk : Groups.Stock.Key) (msg y : Bytes) :
    (Groups.Stock.verify pk msg y).Calls (fun _ => true) 4 ∧ Groups.Plain (Groups.Stock.verify pk msg y) := by
  unfold Groups.Stock.verify
  cases Standard.sigDecode Standards.Fips204.ML_DSA_87 y with
  | none => exact ⟨trivial, trivial⟩
  | some h =>
    dsimp only [Option.elim]
    exact ⟨⟨le_of_eq rfl |>.trans (by norm_num), fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩,
      fun _ _ _ _ => trivial⟩

end Shared.Games.Roster.Stock
