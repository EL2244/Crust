import Rime.BoundSessions.Proof.KeyGeneration.PrfIdeal
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (HiddenKey Prf.honest_lead)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Prf
export Rime.Keygen.Prf (honest_lead)
end Rime.BoundSessions.Keygen.Prf
namespace Rime.BoundSessions.Keygen
open Classical
theorem randoms (tl : Tools) : Randoms @toPrf := fun G T c C' ld _ B _ _ fit _ _ => by
  have a := (Prf.nine_le C' ld (Prf.honest_lead C' ld fit) c B).trans (Prf.spare_le C' ld fit.count c B)
  have b := (Prf.le_drawn C' ld c B).trans (Prf.drawn_le C' ld fit.count c B)
  have := (abs_le.1 ((tl.prfs G.W.prf).1 (HiddenKey G) ((toPrf T c C' ld).run B))).2
  beta_reduce
  linarith
end Rime.BoundSessions.Keygen
