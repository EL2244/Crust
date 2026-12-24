import RimeCapped.Keygen.Proof.ShellSpec
namespace RimeCapped.Keygen.Hops.Shell
open Shared.Games Common
/-- The forger answers a call of an oracle by one call. For each move it makes at most work private calls and asks for at most one signature. -/
def EufShape : Prop := ∀ (G : Setting) (T : Signer G) C' ld w, Fit T C' ld w →
  (toEuf T).Reads Call.isOra (fun _ => false) (fun _ => ()) (fun _ => refused) (fun _ => 1) ∧
  (toEuf T).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) (work G w) ∧
  (toEuf T).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) 1
end RimeCapped.Keygen.Hops.Shell
