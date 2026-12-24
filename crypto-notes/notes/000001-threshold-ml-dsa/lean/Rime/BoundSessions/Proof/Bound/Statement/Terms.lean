import Rime.BoundSessions.Model.Signing
import Rime.BoundSessions.Proof.KeyGeneration.EndSpec
import Rime.Proof.Bound.Statement.Terms
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls hops width)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Finset Shared.Games Common Rime.BoundSessions.Keygen
variable (S : Solvers)
def whole {G : Setting} (T : Signer G) (w : ℕ) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (N : ℕ)
    (rest : (weak : Bool) → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ) : ℝ :=
  S.terms T c C' ld w A v N fun r => let B := (toDealt T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0

end Rime.BoundSessions.Bound
