import Common.Tools.Prog
import Graupel.LockHides.Proof.Count
import Graupel.Proof.Layer.Box.Spec
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common.Hop Graupel.Lock
noncomputable section
namespace Graupel.Proof.Lock
open Classical Function Common Graupel.Proof.Hops
variable {S : Setting} {Q Z α σ E : Type}

theorem near (T : Tools) (start : PMF σ) (ans : Answer σ) (new : Bool) (B : Caller (Call.Reply S)) (v : Gains)
    (bounds : v.Bounds Call.isOracle B) :
    Near ((Redraw.game Family new S.cap mass).chance ((layer start ans).run B))
      ((Redraw.game Family (!new) S.cap mass).chance ((layer start ans).run B))
      (v.freshX 1 S.cap S.cap mass) (v.freshE 1 S.cap S.cap mass) := by
  have prof : (layer (S := S) start ans).Profile Call.isOracle isAsk (max · 1) := fun x s hx => by
    rcases x with (z | k) | _ | _
    · exact ⟨_, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨_, rfl, fun _ => weigh_map _ (weigh_below rfl (le_max_left ..))⟩
    all_goals cases hx
  have own : (layer (S := S) start ans).Own Call.isOracle (onBelow isAsk) B S.cap := by
    refine own_of (layer start ans) _ _ (fun s => (S.cap - s.1.count) * 1) _ (fun _ _ _ => (mul_one _).le)
      (serve_spends (asking ans) (calls_moment _ (a := 0) (b := 0) (d := 1) ?_ ?_ ?_) ?_) (fun _ _ _ => trivial) B
    · exact fun _ _ => ⟨le_rfl, fun _ => trivial⟩
    · exact fun _ _ => Lock.calls_none (fun _ => calls_call _ le_rfl) _
    · exact fun _ _ _ => Law.calls_map.2 (calls_one _)
    · exact fun _ _ _ _ _ => calls_sample _
  have pass := (T.passes _ _ _ _ _ _ _ _ (layer start ans) Call.isOracle isAsk _ prof).1
    ⟨(.start, start.support_nonempty.some)⟩ B v S.cap own bounds
  have := T.redraws (Label S) (Fin 16 → S.Value) Family ((layer start ans).run B) (v.under (max · 1) S.cap) S.cap mass new
    (by unfold mass; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  simpa [Gains.under] using this

end Graupel.Proof.Lock
