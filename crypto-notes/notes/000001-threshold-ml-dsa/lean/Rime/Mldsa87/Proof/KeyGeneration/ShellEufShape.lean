import Rime.Mldsa87.Proof.KeyGeneration.ShellSpec
/-! # Key generation at ML-DSA-87: the calls of the forger of identity keys -/
namespace Rime.Mldsa87.Keygen.Shell
open Shared.Games Common
/-- The forger answers an oracle call by one call of its own oracles and reads no state for it. Each step makes at most
work G w calls of its own oracles and asks for at most one signature. -/
def EufShape : Prop := ∀ (G : Setting) (T : Signer G) C' ld w, Fit T C' ld w →
  (toEuf T).Reads Call.isOra (fun _ => false) (fun _ => ()) (fun _ => refused) (fun _ => 1) ∧
  (toEuf T).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) (work G w) ∧
  (toEuf T).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) 1
end Rime.Mldsa87.Keygen.Shell
