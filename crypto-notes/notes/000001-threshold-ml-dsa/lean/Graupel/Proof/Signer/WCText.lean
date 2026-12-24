import Common.Laws
import Graupel.Statement.Reductions.OffsetPick
import Shared.Gauss.Lemmas.GadgetFreshGraupel
import Shared.Gauss.Lemmas.MaskShamirGraupel
open Common

noncomputable section
namespace Graupel.Proof.Signer.W
open Classical
def steered (w : Vec 6 Fq) (aw : Fin 768 → Moulin.Fp) (sh : Rounded × Vec 6 Fq) : Rounded := digits (w + sh.2) aw sh.1
end Graupel.Proof.Signer.W
