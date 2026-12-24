import Common.Regularity.Proof.Ring
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Oracle.Lifted.OneHLivePath
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common
noncomputable section
namespace Shared.Games.Roster.Wit
open Classical Finset Function
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)

theorem path_of_fixed {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {a : α}
    (h : a ∈ (fixed g p).support) : Games.Lifted.OneH.Live.Path g p a := by
  induction p with
  | ret b => exact ((PMF.mem_support_pure_iff _ _).1 h).symm
  | draw q k ih => obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ⟨x, hx, ih x h⟩
  | ask z k ih => exact ih _ h

end Shared.Games.Roster.Wit
