import Rime.Proof.Figures.Accept
import Rime.Proof.Figures.Dither
import Rime.Proof.Figures.FloorTop
import Rime.Proof.Figures.Join
import Rime.Proof.Figures.Joins
import Rime.Proof.Figures.JointStep
import Rime.Proof.Figures.MarkTop
import Rime.Proof.Figures.NormalBetween
import Rime.Proof.Figures.Put
import Rime.Proof.Figures.Split
import Rime.Proof.Figures.Wit
namespace Rime.Constants
theorem shared : Shared := ⟨fewBad, flat, rises, samples, nonces, checks, picks, fewUneven, cells, puts⟩
theorem holdsMasked : HoldsMasked := holdsMasked_of shared peel split accepts
theorem holdsOpen : HoldsOpen :=
  holdsOpen_of shared split' moved (total counts between puts) (marks counts between puts joins) three_holds dithered step
theorem met : Met := met_of fewBad
end Rime.Constants
