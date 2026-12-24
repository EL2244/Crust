import Refine.Nilas.Proof.Apart
import Refine.Nilas.Proof.Game.All
import Refine.Nilas.Proof.Game.Carry
import Refine.Nilas.Proof.Game.Win
import Refine.Nilas.Proof.Game.Rows
import Refine.Nilas.Proof.Game.BoundU
import Refine.Nilas.Proof.Leak.Bounds
import Refine.Nilas.Proof.Leak.Forgers
import Refine.Nilas.Proof.Bodies
import Refine.Nilas.Proof.Stock.Top
import Refine.Nilas.Proof.Stock.Solve
import Refine.Nilas.Proof.Stock.Outer
import Refine.Nilas.Proof.Seeded.Real
import Refine.Nilas.Proof.Seeded.Box
import Refine.Nilas.Proof.Seeded.IdealTop
import Refine.Nilas.Proof.Seeded.Control
import Refine.Nilas.Proof.Seeded.Rest
import Refine.Nilas.Proof.Seeded.Chain
import Refine.Nilas.Proof.Signs.Honest
import Refine.Nilas.Proof.Signs.Real
import Refine.Nilas.Proof.Signs.Unended
import Nilas.Main
import ShortLived.Main
/-! # The tops of the tie of nilas -/
namespace Refine.Nilas
theorem refines : Claim := claim
theorem carried : Code.Carried := Code.carried_of claim
  (fun Y C g a ps ok good => Code.carries C g a ps ok fun x => Code.follows claim Y C g a ps x ok good) fun _ => Code.winCarries
theorem secure : Code.Secure := Code.secure_of carried
  _root_.Nilas.bound ShortLived.rowsFit
theorem secureRules : Code.SecureRules := Code.secureRules_of carried
  _root_.Nilas.boundRules ShortLived.rowsFit
theorem secureAtRows : Code.SecureAtRows := Code.secureAtRows_of secure secureRules
theorem secureU : Code.SecureU := Code.secureU_of carried _root_.Nilas.U.bound _root_.Nilas.U.boundRules
  ShortLived.rowsFit ShortLived.rowsSplit
theorem secureStockU : Code.SecureStockU := Code.secureStockU_of secureU
theorem fewLists : Code.FewLists := Code.fewLists
theorem listsTested : Code.ListsTested := Code.listsTested
theorem stockCalls : Code.StockCalls := Code.stockCalls
theorem standardIsReal : Code.StandardIsReal := Code.standardIsReal
theorem secureStock : Code.SecureStock := Code.secureStock_of secureAtRows
theorem outer : Code.Outer := Code.outer
theorem forgersSolve : Code.ForgersSolve := Code.forgersSolve
theorem drawsBack : Code.DrawsBack := Code.drawsBack
theorem coinsUnseen : Code.CoinsUnseen := Code.coinsUnseen
theorem staysQuantum : Code.StaysQuantum := Code.staysQuantum
theorem leakCarried : Leaky.Carried := Leaky.carried_of claim fun Y C g a ps x => Code.follows claim Y C g a ps x
theorem leakSecure : Leaky.Secure := Leaky.secure_of leakCarried _root_.Nilas.Leak.bound _root_.Nilas.Leak.boundRules
  ShortLived.rowsFit
theorem leakStaysQuantum : Leaky.StaysQuantum := Leaky.staysQuantum
theorem leakSecureStock : Leaky.SecureStock := Leaky.secureStock_of leakSecure
theorem leakForgers : Leaky.Forgers := Leaky.forgers
theorem leakSecureU : Leaky.SecureU := Leaky.secureU_of leakCarried _root_.Nilas.Leak.boundU _root_.Nilas.Leak.boundRulesU
  ShortLived.rowsFit ShortLived.rowsSplit
theorem seeded : Seeded.Carried := Seeded.carried_of (Seeded.realSide claim) Seeded.nested (Seeded.Ideal.idealSide claim)
theorem seededCarriedRules : Seeded.CarriedRules :=
  Seeded.carriedRules_of (Seeded.realSide claim) Seeded.nested (Seeded.Ideal.idealSide claim)
theorem seededAtRows : Seeded.SeededAtRows := Seeded.seededAtRows_of seeded secureAtRows
theorem seededRules : Seeded.SeededRules := Seeded.seededRules_of seededCarriedRules secureRules
theorem streamGivesShare : Seeded.StreamGivesShare := Seeded.streamGivesShare claim
theorem seededAtRowsQuantum : Seeded.SeededAtRowsQuantum := Seeded.seededAtRowsQuantum_of seededCarriedRules secureRules
theorem seededStock : Seeded.SeededStock :=
  Seeded.seededStock_of seeded seededCarriedRules secureStock secureStockU secureRules secureU listsTested
theorem seededForgers : Seeded.SeededForgers := Seeded.seededForgers_of seeded seededCarriedRules secureStock
theorem seededShadows : Seeded.Shadows := Seeded.shadows_of _root_.Nilas.solvers _root_.Nilas.U.solvers
theorem seededSolvers : Seeded.Solvers := Seeded.solvers
theorem backReduces : Seeded.BackReduces := Seeded.backReduces
theorem hashes : Bodies := bodies
theorem bodiesRun : Joins := joins
theorem onBodies : OnBodies := onBodies_of refines
theorem outputs : Outputs := Signs.outputs
theorem unended : Unended := Signs.unended
theorem honestSigns : HonestSigns := Signs.honestSigns
theorem laterSigns : LaterSigns := Signs.laterSigns
theorem realSigns : RealSigns := Signs.realSigns
theorem apart : Apart.Same := Apart.same
end Refine.Nilas
