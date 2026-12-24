import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignBase
noncomputable section
namespace Rime.Estimates.Live.Sign.D
open Classical Function Common
open Finset hiding image_zero
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Goes onGame fixed_lower wins_of fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_map ev_call ev_mem mem_bind mem_ev mem_unif fixed_via image_zero any any_mem)
variable {G : Setting}
def group (G : Setting) : Group G := ⟨0, 0, 0, fun _ => 0, fun j => if Honest j ∧ ¬ G.pairs then some (G.W.identity.gen 0).1 else none⟩
def share (i : Party G) : Share G := ⟨i, 0, fun _ => 0⟩
theorem mem_mapM {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → Prog Z V β) (b : β) :
    ∀ l : List α, (∀ a ∈ l, b ∈ (fixed g (f a)).support) → l.map (fun _ => b) ∈ (fixed g (l.mapM f)).support
  | [], _ => mem_ev rfl
  | a :: l, h => by
    rw [List.mapM_cons]
    exact mem_bind (h a List.mem_cons_self) (mem_bind (mem_mapM g f b l fun a m => h a (List.mem_cons_of_mem _ m)) (mem_ev rfl))
end Rime.Estimates.Live.Sign.D
