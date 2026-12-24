import Rime.Proof.End.Faces.Spec
import Rime.Proof.HashBytes.Spec
noncomputable section
namespace Rime.Whole
open Classical Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
variable {G : Setting} {T : Signer G}
def Past (C : Coding T) (whole : Bool) (k n : ℕ) : OnRow (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  fun X o' F data fits => Hop.Solver ((toTyped C whole).comp X) Ask.isOra o' (fun A => F ((toTyped C whole).run A))
    (fun s => ((), data s.2)) (fits ·.2) (weight whole k) (2 * n) False
def EndRows : Prop := (EachOpen fun _ _ C' ld x => ∀ r C whole, FourOpen C' ld x r (Past C whole)) ∧
  EachMasked fun _ _ C' ld x => ∀ r C whole, FourMasked C' ld x r (Past C whole)
end Rime.Whole
