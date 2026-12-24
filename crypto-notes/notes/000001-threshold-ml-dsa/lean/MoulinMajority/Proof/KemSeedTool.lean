import Common.Hops.Proof.Eval
import Common.Hops.Proof.ToolsHold
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Task
open Common.Hop
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common Shared.Gauss
variable {N H X I Q α : Type} {Y : X → Type} {R : Q → Type}

def isAsk {may : H → X → Prop} : Keyed.Call N may → Bool | .ask .. => true | _ => false
theorem isAsk_eq {may : H → X → Prop} : (isAsk : Keyed.Call N may → Bool) = (· matches .ask ..) :=
  funext fun x => by cases x <;> rfl

theorem keys_atop (may : H → X → Prop) [Fintype N] [Nonempty N] [Fintype H] [∀ x, Countable (Y x)]
    (ν : (x : X) → PMF (Y x)) (b : ℕ) (hb : ∀ x, (Finset.univ.filter (may · x)).card ≤ b)
    (L : Layer I R α Unit (Keyed.Call.Reply (N := N) Y may) Bool) [Nonempty L.σ] {o : Q → Bool} {w M : ℕ}
    (pro : L.Profile o isAsk fun k => max k 1)
    (st : L.Steps o (onBelow isAsk) (fun _ => True) w) {B : I → Prog Q R α} {v : Gains}
    (hv : v.Bounds o B) (hM : Sends o B M) {n : ℕ} (hn : w * (M + 2) ≤ n) :
    Near ((Keyed.early may ν).chance (L.run B)) ((Keyed.late may ν).chance (L.run B))
      (v.hideX 1 n (b / Fintype.card N))
      (v.hideE 1 n (b / Fintype.card N) + Fintype.card H ^ 2 / (2 * Fintype.card N)) := by
  rw [isAsk_eq] at pro st
  have ow := tools.owns _ _ _ _ _ _ _ _ L o (onBelow (· matches .ask ..)) B M hM
  have own := ow.2.2 _ _ hn (ow.1 _ _ st)
  have := tools.keyed N H X Y may ν b (L.run B) _ hb ((tools.passes _ _ _ _ _ _ _ _ L o _ _ pro).1 ‹_› B v _ own hv)
  simpa [Gains.under] using this
end MoulinMajority.KemSeed
