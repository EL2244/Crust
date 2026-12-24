import RimeCapped.Keygen.Proof.PrfIdeal
namespace RimeCapped.Keygen.Hops
open Classical
theorem randoms (tl : Tools) : Randoms @toPrf := fun G T c C' ld _ B _ _ fit _ _ => by
  have a := (Prf.nine_le C' ld c B).trans (Prf.spare_le C' ld fit.count c B)
  have b := (Prf.le_drawn C' ld c B).trans (Prf.drawn_le C' ld fit.count c B)
  have := (abs_le.1 (tl.prfs G.W.prf (HiddenKey G) ((toPrf T c C' ld).run B))).2
  beta_reduce
  linarith
end RimeCapped.Keygen.Hops
