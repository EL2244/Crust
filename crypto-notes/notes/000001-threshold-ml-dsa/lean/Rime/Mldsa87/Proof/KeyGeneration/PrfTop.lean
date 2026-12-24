import Rime.Mldsa87.Proof.KeyGeneration.PrfIdeal
import Rime.Mldsa87.Proof.PrfTop
namespace Rime.Mldsa87.Keygen
open Classical
theorem randoms (tl : Tools) : Randoms @toPrf := fun G T c C' ld _ B _ _ fit _ _ => by
  have a := (Prf.nine_le C' ld (Prf.honest_lead C' ld fit) c B).trans (Prf.spare_le C' ld fit.count c B)
  have b := (Prf.le_drawn C' ld c B).trans (Prf.drawn_le C' ld fit.count c B)
  have := (abs_le.1 (Hyb.prfs tl.fixes G.W.prf (HiddenKey G) ((toPrf T c C' ld).run B))).2
  beta_reduce
  linarith
end Rime.Mldsa87.Keygen
