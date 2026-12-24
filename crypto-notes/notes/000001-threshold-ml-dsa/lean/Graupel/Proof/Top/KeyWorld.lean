import Common.Laws
import Common.MLDSA
import Shared.Gauss.Lemmas.GadgetFreshGraupel
/-! # The stock signer and key-only forgery

The definitions are those of Common.MLDSA and Common.Hardness. -/
noncomputable section
namespace Common

attribute [-instance] Shared.MldsaGraupel.Gadget.Fresh.instFactPrimeQ
end Common
