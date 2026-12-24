import Rime.BoundSessions.Proof.Agreement.KeyPlan
import Rime.BoundSessions.Proof.KeyGeneration.ShellSpec
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Fit)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell Cell.law Low W base found serve up upper)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.Keygen.Shell (Ending)
end Rime.BoundSessions.Agreement.Keygen.Shell
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (Event Now Stray found mark opening serve signer toEuf watch)
end Rime.BoundSessions.Agreement.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shell
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}

def ending (c : Agreement.Event) (f : Forgery G) (s : Now T) : Low T Ending := do
  let x ← found f s; let b ← (raise ((game T c).last f s.1)).via base
  let g ← (s.1.description.elim (pure none) fun p => (check (T := T) p f.recoveryData).run).via base
  pure ⟨b, g.map (·.gid), x.isSome⟩
def noted (T : Signer G) (c : Agreement.Event) (E : Ending → Now T → Prop) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (laws Ora.law Cell.law) (V := Below T) (opening T) (fun x s => (serve x s).via signer)
    fun f s => (fun e => decide (E e s)) <$> ending c f s
def apart (T : Signer G) (c : Agreement.Event) (E : Ending → Now T → Prop) :=
  (noted T c E).logged Call.isOra watch fun b _ l => b ∧ Apart mark l

def Charges : Prop := Outer fun {G} T c _ _ A v n => (seeded T c).chance A ≤ v.collide 1 n (1 / 2 ^ 512) +
  ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((toEuf T).run A)) + (apart T c Stray).chance A +
  ∑ r ∈ range (G.W.qG + 1), (apart T c (Event r)).chance A
def Strays : Prop := ∀ G (T : Signer G) c C' ld w A, Fit T C' ld w → (apart T c Stray).chance A = 0
def Types : Prop := ∀ G (T : Signer G) c C' ld w A r, Fit T C' ld w → r ≤ G.W.qG →
  (apart T c (Event r)).chance A ≤ (boxed C' ld 0 T c).chance ((upper C' ld T r).run A)
end Rime.BoundSessions.Agreement.Keygen.Shell
