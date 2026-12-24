import Rime.BoundSessions.Proof.Agreement.KeyShellSpec
import Rime.BoundSessions.Proof.KeyGeneration.ShellCorr
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Fit)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell W answer claim serve step text)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (Corr Event Inv mark reads serve watch)
end Rime.BoundSessions.Agreement.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shell
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G) (r : ℕ)
def Lasts : Prop := ∀ G (T : Signer G) c C' ld w g r f S t, Fit T C' ld w → r ≤ G.W.qG → Inv g S → Corr g C' ld r S t →
  fixed g ((fun y => decide (Event r y.1 S.1 ∧ Apart mark y.2)) <$> (ending c f S.1).serve (logger watch) S.2) true ≤
  fixed g ((OptionT.run do
      let p ← OptionT.mk (pure t.1.params); let x ← text G.W.h 0 (check p f.recoveryData)
      discard (OptionT.mk (pure (← claim t.1 f.recoveryData x))); pure (f.ctx, f.msg, f.first, f.second)).serve (answer C' ld 0) t.2 >>= fun o =>
    raise ((boxed C' ld 0 T c).last o.1 o.2)) true
end Rime.BoundSessions.Agreement.Keygen.Shell
