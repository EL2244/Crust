import Rime.Estimates.Repair.Proof.MoveWrapOneLate
import Rime.Estimates.Repair.Proof.MoveWrapPadDefs
open Common.Hop Rime.Estimates.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (serve_via serve_still)
variable {G : Setting} {T : Signer G} [M : Caps] {β : Type}
def pLayer (T : Signer G) (c : Win) := layerOf law3 ((fFirst 4 T c).via pKeys.route)
  (fun x st => (Law.nest (mhost 4) down x st).via pKeys.route) fun a st => (fLast 4 T c a st).via pKeys.route
theorem late_pserve (p : Prog (Z3 T) (V3 T) β) :
    (p.via pKeys.route).serve (Hop.under (V3 T) pLateHost) [] = (·, []) <$> p.via pThree.route := by
  rw [Keygen.serve_via]; exact Keygen.serve_still late_proute p
theorem late_pchance (tl : Tools) (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (Keyed.late (Y := PY G) mayP (fun _ => unif _)).chance ((pLayer T c).run A) = (flat 4 T c).chance A := by
  rw [late_pbox, pLayer, box_layer (J := fun _ t => t = []) ((fFirst 4 T c).via pThree.route)
    (fun x st => (Law.nest (mhost 4) down x st).via pThree.route) (fun a st => (fLast 4 T c a st).via pThree.route)
    ?_ ?_ ?_ A, flat_f]
  · exact on_relabel tl pThree pBack pthree_back pthree_law _ _ _ A
  · rw [late_pserve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => rfl⟩
  · rintro x s t rfl; rw [late_pserve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => rfl⟩
  · rintro a s t rfl; rw [late_pserve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
end Rime.Estimates.Repair.Moves.Wrap
