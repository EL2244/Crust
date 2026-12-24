import Meta.Num
import Sylvanite.Spec.ParShape
/-! The suites, and the numbers of Spec/ParShape.lean and Spec/ParSuites.lean as functions of the suite. -/
namespace Sylvanite

inductive SuiteId | P192T | V192 | V192T | B192

namespace SuiteId
@[reducible] protected def tagged : SuiteId → Bool | .P192T => true | .V192 => false | .V192T => true | .B192 => false
@[reducible] protected def verifiable : SuiteId → Bool | .P192T => false | .V192 => true | .V192T => true | .B192 => true
/-- Bits of soundness per rejected response. -/
@[reducible] protected def e : SuiteId → Nat | .P192T => 0 | .V192 => 39 | .V192T => 39 | .B192 => 42
@[reducible] protected def points : SuiteId → Nat
  | .P192T => Par.points_P192T | .V192 => Par.points_V192 | .V192T => Par.points_V192T | .B192 => Par.points_B192
@[reducible] protected def thinBits : SuiteId → Nat
  | .P192T => Par.thin_P192T | .V192 => Par.thin_V192 | .V192T => Par.thin_V192T | .B192 => Par.thin_B192
@[reducible] protected def clThr : SuiteId → Nat
  | .P192T => Par.clThr_P192T | .V192 => Par.clThr_V192 | .V192T => Par.clThr_V192T | .B192 => Par.clThr_B192
@[reducible] protected def keyThr : SuiteId → Nat
  | .P192T => Par.keyThr_P192T | .V192 => Par.keyThr_V192 | .V192T => Par.keyThr_V192T | .B192 => Par.keyThr_B192
@[reducible] protected def βMax : SuiteId → Nat
  | .P192T => Par.betaMax_P192T | .V192 => Par.betaMax_V192 | .V192T => Par.betaMax_V192T | .B192 => Par.betaMax_B192
@[reducible] protected def l1 : SuiteId → Nat
  | .P192T => Par.l1_P192T | .V192 => Par.l1_V192 | .V192T => Par.l1_V192T | .B192 => Par.l1_B192
@[reducible] protected def K : SuiteId → Nat
  | .P192T => num(K_P192T) | .V192 => num(K_V192) | .V192T => num(K_V192T) | .B192 => num(K_B192)
@[reducible] protected def qloss : SuiteId → Nat
  | .P192T => num(qloss_P192T) | .V192 => num(qloss_V192) | .V192T => num(qloss_V192T) | .B192 => num(qloss_B192)
@[reducible] protected def simBits : SuiteId → Nat
  | .P192T => num(simBits_P192T) | .V192 => num(simBits_V192) | .V192T => num(simBits_V192T) | .B192 => num(simBits_B192)
@[reducible] protected def viewBits : SuiteId → Nat
  | .P192T => num(viewBits_P192T) | .V192 => num(viewBits_V192) | .V192T => num(viewBits_V192T) | .B192 => num(viewBits_B192)
@[reducible] protected def blindBits : SuiteId → Nat
  | .P192T => num(blindBits_P192T) | .V192 => num(blindBits_V192) | .V192T => num(blindBits_V192T) | .B192 => num(blindBits_B192)
@[reducible] protected def qblindBits : SuiteId → Nat
  | .P192T => num(qblindBits_P192T) | .V192 => num(qblindBits_V192) | .V192T => num(qblindBits_V192T) | .B192 => num(qblindBits_B192)
@[reducible] protected def runBits : SuiteId → Nat
  | .P192T => num(runBits_P192T) | .V192 => num(runBits_V192) | .V192T => num(runBits_V192T) | .B192 => num(runBits_B192)
@[reducible] protected def tagBits : SuiteId → Nat
  | .P192T => num(tagBits_P192T) | .V192 => num(tagBits_V192) | .V192T => num(tagBits_V192T) | .B192 => num(tagBits_B192)
@[reducible] protected def keyRate : SuiteId → Nat
  | .P192T => num(keyRate_P192T) | .V192 => num(keyRate_V192) | .V192T => num(keyRate_V192T) | .B192 => num(keyRate_B192)
@[reducible] protected def blindRate : SuiteId → Nat
  | .P192T => num(blindRate_P192T) | .V192 => num(blindRate_V192) | .V192T => num(blindRate_V192T) | .B192 => num(blindRate_B192)
@[reducible] protected def dummyRate : SuiteId → Nat
  | .P192T => num(dummyRate_P192T) | .V192 => num(dummyRate_V192) | .V192T => num(dummyRate_V192T) | .B192 => num(dummyRate_B192)
@[reducible] protected def tries : SuiteId → Nat
  | .P192T => num(tries_P192T) | .V192 => num(tries_V192) | .V192T => num(tries_V192T) | .B192 => num(tries_B192)
@[reducible] protected def mask : SuiteId → Nat
  | .P192T => num(mask_P192T) | .V192 => num(mask_V192) | .V192T => num(mask_V192T) | .B192 => num(mask_B192)
@[reducible] protected def viewUnits : SuiteId → Nat
  | .P192T => num(viewUnits_P192T) | .V192 => num(viewUnits_V192) | .V192T => num(viewUnits_V192T) | .B192 => num(viewUnits_B192)
@[reducible] protected def encUnits : SuiteId → Nat
  | .P192T => num(encUnits_P192T) | .V192 => num(encUnits_V192) | .V192T => num(encUnits_V192T) | .B192 => num(encUnits_B192)
@[reducible] protected def zk : SuiteId → Nat
  | .P192T => num(zk_P192T) | .V192 => num(zk_V192) | .V192T => num(zk_V192T) | .B192 => num(zk_B192)
end SuiteId
end Sylvanite
