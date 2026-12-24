import Rime.BoundSessions.Proof.KeyGeneration.ShellSpec
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
open Shared.Games Common
def EufShape : Prop := ∀ (G : Setting) (T : Signer G) C' ld w, Fit T C' ld w →
  (toEuf T).Reads Call.isOra (fun _ => false) (fun _ => ()) (fun _ => refused) (fun _ => 1) ∧
  (toEuf T).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) (work G w) ∧
  (toEuf T).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) 1
end Rime.BoundSessions.Keygen.Shell
