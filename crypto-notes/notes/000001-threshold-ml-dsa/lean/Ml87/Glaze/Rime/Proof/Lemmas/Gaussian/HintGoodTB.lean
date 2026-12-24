import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodDB1
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodDB2
-- A copy of `Rime.Proof.Lemmas.Gaussian.HintGoodTB`, cut to what is used here, with no constant changed.
namespace Rime.Lemmas.GaussianHints.Good

theorem b_total : total 8 7 11000 b1 b2 ≤ 1 / 2 ^ 10159 := by decide +kernel

end Rime.Lemmas.GaussianHints.Good
