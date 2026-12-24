import MoulinUnaided.Proof.Whole.Channels.LateMarkCountLayer
import MoulinUnaided.Proof.Whole.Channels.MarkCountMove
import MoulinUnaided.Whole.ProtocolView
open Moulin.Engine MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Engine.Shared
open MoulinUnaided.Whole.CrsLayer (upper)
open MoulinUnaided.Whole.SeedLayer (Taking)
open Moulin.Engine.Pace
variable {G : Setup} {F : Face G} {α ι X : Type}
def _root_.MoulinUnaided.Whole.CrsLayer.Tell.heavy : Whole.CrsLayer.Tell F ι X → Bool | .move y => y.heavy | .start .. => true | _ => false
theorem cost_answer {D N : ℕ} (hD : 192 * 16384 + 1 ≤ D)
    (hb : ∀ ρ v, Cost (price N) (inTop F (F.box none (.toss ρ v))) 0 fun _ => True) (ρ : Rules G) (s) (y : Move F) {u : World G}
    (h : Pace.Waits D u.runs) :
    Cost (price N) (answer ρ (fun _ => s) (real ρ) y u) (load D N y) fun z => Pace.Waits D z.2.runs := by
  cases y
  case start j t => exact Pace.cost_answer hD hb ρ s (.start j t) h
  case coin e d =>
    rw [answer]
    split_ifs
    exacts [h, Pace.cost_answer hD hb ρ noStr (.coin e d) h]
  case base x => exact Pace.cost_answer hD hb ρ noStr (.base x) h
  case audit c => exact Pace.cost_answer hD hb ρ noStr (.audit c) h
  case pass c v => exact Pace.cost_answer hD hb ρ noStr (.pass c v) h
  case reply c r held off => exact Pace.cost_answer hD hb ρ noStr (.reply c r held off) h
  case look => exact h
variable {It Pad Share Long : Type} (D : Finset (Fin 256)) (V : Taking F α) (S : Whole.BaseView.Side F It Pad Share Long V.σ)
theorem _root_.MoulinUnaided.Whole.ProtocolView.act_once (y) : ((stack D V S).act y).Calls Act.heavy 1 := by
  cases y
  case other e => exact e.elim
  all_goals exact ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem _root_.MoulinUnaided.Whole.ProtocolView.look_none : (stack D V S).look.Calls Act.heavy 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end MoulinUnaided.Engine.Shared
