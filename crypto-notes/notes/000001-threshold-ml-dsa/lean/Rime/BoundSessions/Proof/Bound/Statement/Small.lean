import Rime.BoundSessions.Proof.Bound.Statement
import Rime.Proof.Bound.Statement.Small
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Within)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Finset Shared.Games Common Rime.BoundSessions.Keygen
def HardKey {G : Setting} (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (ε δ : ℝ) : Prop :=
  (∀ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ ε) ∧ ∀ r < G.W.qG, let B := (upper C' ld T r).run A
    (∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run B)) ≤ ε) ∧
    (∀ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run B) ()) ≤ ε) ∧
    (c = .strong → Strong.msis ((Sess.toMsis T C').run ((toDealt T C' ld r).run A)) ≤ δ)
def Keeps {G : Setting} {T : Signer G} (A : Foe T) (q d h N : ℕ) : Prop :=
  Within q d h N ∧ A.Caps Call.isOra 1 q d h ∧ Sends Call.isOra A.shadow N
end Rime.BoundSessions.Bound
