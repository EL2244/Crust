import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodDA1
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodDA2
-- A copy of `Rime.Proof.Lemmas.Gaussian.HintGoodTA`, cut to what is used here, with no constant changed.
namespace Rime.Lemmas.GaussianHints.Good

theorem a_total : total 8 7 1400 a1 a2 ≤ 1 / 2 ^ 401 := by decide +kernel

end Rime.Lemmas.GaussianHints.Good
