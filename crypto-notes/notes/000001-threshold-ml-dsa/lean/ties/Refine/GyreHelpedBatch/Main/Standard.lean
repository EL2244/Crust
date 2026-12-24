import Refine.GyreHelpedBatch.Statement.Play.Standard
import Refine.GyreHelpedBatch.Main.Public
import Refine.GyreHelpedBatch.Main.Oracle
import GyreHelped.Standard.Main
/-! # Top theorems on the games on the code, down to FIPS 204 as written -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Classical Finset Common Common.Regularity _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Query chance liftCost
open Gyre.Standard (forging Requests)
open Fips204 (real)
open Mldsa (used)
open scoped BigOperators

theorem standard (pre S) (k n : ℕ) (B : Fips204.Fixed.IdealForger) (hB : ∀ pk, (B pk).Calls Sum.isRight n) :
    W.euf65 true 1000 B ≤ forging real used pre S k false B n ∧ Requests real used pre S k B n :=
  _root_.GyreHelped.Standard.step (X := real) (b := used) (by decide) pre S k n B hB
theorem Public.toStandard : Public.ToStandard := fun w c O key B count n Qc QG Qb Rk E R k pre S h => by
  have st g := standard pre S k n _ (cellsAsks' c.p lock slots H GyreHelped.expand
    (Public.toModel O key B) n _ _ _ _ 1000 g c.ok le_rfl ((Public.carries w c O key B count n).2 _ _ _ _ _ _ h))
  refine ⟨(Public.unforgeable w c O key B count n Qc QG Qb Rk E R 1000 h (by decide)).trans ?_, fun g => (st g).2⟩
  exact add_le_add_left (sum_le_sum fun g _ =>
    add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (st g).1 _) _) _) _) _
theorem Hashed.toStandard : Hashed.ToStandard := fun w c named B count n Q Qc Qb Rk E a k pre S h => by
  have st (g : ℕ) := standard pre S k n _ (@cellsAsks' c.p lock slots H GyreHelped.expand
    (Hashed.toModel named B) n _ _ _ _ 1000 g c.ok le_rfl (Hashed.lifts w c named B count n Q Qc Qb Rk E a h).2)
  have u := Hashed.unforgeable w c named B count n Q Qc Qb Rk E a 1000 h (by decide)
  dsimp only at u ⊢
  refine ⟨u.trans (add_le_add (add_le_add (sum_le_sum fun g _ => ?_) le_rfl) le_rfl), fun g => (st g).2⟩
  exact add_le_add (add_le_add (add_le_add (add_le_add (st g).1 le_rfl) le_rfl) le_rfl) le_rfl
end Refine.GyreHelpedBatch.Play
