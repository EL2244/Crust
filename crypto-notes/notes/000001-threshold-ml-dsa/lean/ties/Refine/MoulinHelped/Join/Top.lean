import Refine.MoulinHelped.Join.FedBound
import Refine.MoulinHelped.Join.FedTop
import Refine.MoulinHelped.Join.KeepsReply
import Refine.MoulinHelped.Join.KeepsSign
import Refine.MoulinHelped.Join.KeepsStart
import MoulinHelped.Model.KeyOnly
open MoulinHelped
/-! # The claims on a party's calls carry the wins over to the game on bytes -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

theorem keeps_with {α : Type} (h : PartyClaim) (bits : System.Platform.numBits = 64) (ok : k.Ok) (laid : Laid G) (sized : Sized k.K)
    {win : Tables → World G → α → Prop} {last : α → State G → Box.X Bool} (hw : ∀ X Ready Signs M n w t s a, Env k X Ready Signs M →
      Tied k X Ready Signs n w t s → win X w a → Tables.valueOf X.ora (last a s.1.2.2.2) = true)
    (r : Rest) (M : ℕ) (reach : Reach G M) : KeepsTie k r M win last := by
  intro d X
  obtain ⟨h1, h2, ⟨Ready, er, lo, sh, h3, h4⟩, h5, -⟩ := h bits G X laid sized
  let Signs : Phases G := ⟨er, lo, sh⟩
  have E : Env k X Ready Signs M := ⟨bits, ok, laid, sized, rfl, reach, h1, h2, h3, h4, h5⟩
  refine ⟨Tied k X Ready Signs, tied_first, fun ch x u n w t s T hn => ?_, fun _ _ _ _ T => T.whole, fun a n w t s T => hw X _ _ M n w t s a E T⟩
  cases x
  exacts [tied_ora T _, tied_fn T _, tied_committee E T _ _, tied_start E T (hn rfl) _ _, tied_reply E T _ _, tied_stop E T _,
    tied_sign E T (hn rfl) _ _]
theorem keeps_of_party {α : Type} (h : PartyClaim) (bits : System.Platform.numBits = 64) (ok : k.Ok) (laid : Laid G) (sized : Sized k.K)
    {win : Tables → World G → α → Prop} {last : α → State G → Box.X Bool}
    (hw : ∀ X Ready Signs n w t s a, Tied k X Ready Signs n w t s → win X w a → Tables.valueOf X.ora (last a s.1.2.2.2) = true)
    (r : Rest) (M : ℕ) (reach : Reach G M) : KeepsTie k r M win last :=
  keeps_with h bits ok laid sized (fun X R S _ n w t s a _ => hw X R S n w t s a) r M reach
/-- If each call of a party meets its claim, a win on the code is no likelier than in the game on bytes. -/
theorem transfer (h : PartyClaim) : Transfer := fun bits _ _ ok laid sized =>
  ⟨fun b => carried_of_keeps (verdict_noDraw b) (keeps_of_party h bits ok laid sized fun _ _ _ _ _ _ _ a T => tied_won T b a),
    carried_of_keeps broken_noDraw (keeps_of_party h bits ok laid sized fun _ _ _ _ _ _ _ _ T => tied_broken T)⟩
/-- If each call of a party meets its claim, the bounds of the game on bytes hold of the code. -/
theorem bounded (h : PartyClaim) : Bounded := Fed.bounded (transfer h)
theorem carried_stock (h : PartyClaim) (bits : System.Platform.numBits = 64) (ok : k.Ok) (laid : Laid G) (sized : Sized k.K) (all b : Bool) :
    Carried k (fun X w a => w.Won X b a ∧ KeyOnly.Counts all a) (KeyOnly.stock all b) :=
  carried_of_keeps (fun a s => (verdict_noDraw b a s).map _) (keeps_of_party h bits ok laid sized fun _ _ _ _ _ _ _ a T w => by
    rw [KeyOnly.stock, ev_map', tied_won T b a w.1, decide_eq_true w.2]; rfl)
end Refine.Helped
