import Rime.Mldsa87.Proof.Game.Caps
import Rime.Mldsa87.Proof.Game.SessA
import Rime.Mldsa87.Proof.Game.SessB
namespace Rime.Mldsa87.MaskedForm.Model.Plan
theorem offer : Offer := fun ρ hρ W g k s u => have r := room' ρ hρ W g k s u
  Sess.offer logged r.1 fun l l' gid e => (r.2.2 l l' gid e).1
theorem commit : Commit := fun ρ hρ W g k s u => have r := room' ρ hρ W g k s u
  Sess.commit logged r.1 (fun l l' gid e => (r.2.2 l l' gid e).1) fun l l' gid e => (r.2.2 l l' gid e).2.1
theorem reveal : Reveal := fun ρ hρ W g k s u => have r := room' ρ hρ W g k s u
  Sess.reveal logged r.1 fun l l' gid e => (r.2.2 l l' gid e).2.2
theorem sign : Sign := fun _ _ _ _ _ _ _ => Sess.sign logged
end Rime.Mldsa87.MaskedForm.Model.Plan
