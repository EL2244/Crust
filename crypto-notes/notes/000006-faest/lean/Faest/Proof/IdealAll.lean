import Faest.Proof.IdealBaseUniform
import Faest.Proof.IdealForge
import Faest.Proof.IdealForgeLevels
import Faest.Proof.IdealForgeSane
import Faest.Proof.IdealGs
import Faest.Proof.IdealGuess
import Faest.Proof.IdealInj
import Faest.Proof.IdealMu
import Faest.Proof.IdealOpen
import Faest.Proof.IdealOw
import Faest.Proof.IdealOwShape
import Faest.Proof.IdealPrg
import Faest.Proof.IdealPrp
import Faest.Proof.IdealSanity
import Faest.Proof.IdealSearch
import Faest.Proof.IdealSpr
import Faest.Proof.IdealTree
/-! The theorems of the ideal-cipher model. -/
namespace Faest

theorem forgeryIdeal : ForgeryIdeal := forgery_of idealTreeOpened idealInj idealSPR
theorem levelsIdeal : LevelsIdeal := levels_of forgeryIdeal

end Faest
