import Refine.GyreHelpedBatch.Statement.Play.Own
import Refine.GyreHelpedBatch.Main.Raw
import GyreHelped.Own.Main
/-! # Top theorems on the games on the code, with MLWE at the masks' own width -/
namespace Refine.GyreHelpedBatch.Play
open _root_.GyreHelped.Own (terms)

theorem Public.ownWidth : Public.OwnWidth := fun w c O key B count n Qc QG Qb Rk E R k pre S h => by
  have u := (Public.toStandard w c O key B count n Qc QG Qb Rk E R k pre S h).1
  dsimp only at u ⊢
  simpa only [terms _] using u
theorem Hashed.Raw.ownWidth : Hashed.Raw.OwnWidth := fun w c named B count n Q Qc Qb Rk E a k pre S h => by
  have u := (Hashed.Raw.toStandard w c named B count n Q Qc Qb Rk E a k pre S h).1
  dsimp only at u ⊢
  simpa only [terms _] using u
end Refine.GyreHelpedBatch.Play
