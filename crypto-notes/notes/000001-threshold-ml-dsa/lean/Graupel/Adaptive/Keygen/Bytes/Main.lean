import Graupel.Adaptive.Keygen.Bytes.Statement
import Graupel.Adaptive.Keygen.Joined
import Graupel.Keygen.Links.Bytes.Main
/-! # The running digest on bytes, under adaptive corruption: the theorem -/
namespace Graupel.Adaptive.Keygen.Bytes
open Common

theorem unforgeable : Holds := fun T N J loads E F c n Q K₀ _ _ κ A qH q qF qK M m' l l' u _ _ _ ε bytes h1 h2 ε0 blind right => by
  refine (Joined.unforgeable T N J loads E F c n Q K₀ κ A qH q qF qK M m' l l' u ε h1 h2 ε0 blind right).trans
    (add_le_add_left (add_le_add_right (add_le_add_right (le_of_eq_of_le (congrArg _ ?_) (Keygen.Links.Bytes.parting_le bytes _)) _) _) _)
  simp only [SessionsKeyed.toHash, met, ← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
end Graupel.Adaptive.Keygen.Bytes
