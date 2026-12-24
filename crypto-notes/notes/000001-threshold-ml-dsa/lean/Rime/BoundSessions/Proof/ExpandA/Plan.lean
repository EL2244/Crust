import Rime.BoundSessions.Proof.ExpandA.Spec
import Rime.BoundSessions.Proof.HashBytes.Plan
import Rime.Proof.ExpandA.Plan
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.Reply Ask.isOra Slots narrow read)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Wide
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Keygen
variable {I Q α Z O β : Type} {R : Q → Type}
def Plants : Prop := ∀ G (T : Signer G) c C' ld r (A : Attacker T), (∀ x, Countable (T.A x)) →
  (dealtGame T c C').chance ((toDealt T C' ld r).run ((toMat T).run A)) = (dealtGame T c C').chance ((planted T C' ld r).run A)
def Slotting : Prop := ∀ G (T : Signer G) C' ld w l, Keygen.Fit T C' ld w → Whole.Ending l →
  (∃ σ, Slots { BoundSessions.game T .weak with last := l } Call.isOra Plain typed (.ora <| .a ·) (fun _ A => A) σ (work G w)) ∧
  ∀ C : Whole.Coding T, ∃ σ, Slots (Whole.game C false l) Whole.Ask.isOra (Bare C) (bytes C) (.hash <| .a ·) (fun _ A => A) σ (work G w)
def Passing : Prop :=
  (∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) ok ask read A (v : Gains) N, (∀ rho, o (ask rho)) → v.Bounds (Ask.isOra o) A →
    Sends (Ask.isOra o) A N → let B := (narrow I R α ok ask read).run A; (v.under (· + 1) 0).Bounds o B ∧ Sends o B N) ∧
  ∀ G (T : Signer G), (∀ (C : Whole.Coding T) A (v : Gains) N, v.Bounds (Ask.isOra Whole.Ask.isOra) A → Sends (Ask.isOra Whole.Ask.isOra) A N →
      v.Bounds mark ((toWide C).run A) ∧ Sends mark ((toWide C).run A) N) ∧
    ∀ C' ld w r A (v : Gains) N, Keygen.Fit T C' ld w → v.Bounds mark A → Sends mark A N → let B := (planted T C' ld r).run A
      (v.under (max · (width G)) ((w + 1) * (N + 2))).Bounds Dealt.Call.isOra B ∧ Sends Dealt.Call.isOra B (N + 2)
def Commutes : Prop := ∀ G (T : Signer G) (C : Whole.Coding T) (A : Both C), (Whole.toTyped C false).run
  ((narrow _ Whole.Ask.Reply _ (Bare C) (.hash <| .a ·) fun _ A => A).run A) = (toMat T).run ((toWide C).run A)
end Rime.BoundSessions.Wide
