import Graupel.Proof.SignSetCount
import Graupel.Proof.TwoSignSetStep
open Common.Hop
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps eCell own)
export Graupel (keyTestRate firstGood)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.SetAt
export Graupel.Proof.Sign.SetAt (Good asking asks calls_forges isAsk left own_of serve_spends)
end Graupel.Proof.Two.Sign.SetAt
noncomputable section
namespace Graupel.Proof.Two.Sign.SetAt
open Classical Function Graupel.Proof.Games Common
open Common (Layer Gains onBelow)
variable (C : Caps) (E : Engine)
attribute [local irreducible] Signer.least offsetPoint firstGood

theorem profile : (toRedraw C E).Profile Sign.Call.isOra isAsk (max · 1) := fun x s hx => by
  rcases x with ((y | ⟨τ, j, sd⟩) | z) | _ | _
  · exact ⟨asking (.inl (.h y)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  · exact ⟨asking (.inl (.hide τ j sd)), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  · exact ⟨asking (.inr z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  all_goals cases hx
theorem owned (B) : (toRedraw C E).Own Sign.Call.isOra asks B (own C) := by
  refine own_of (toRedraw C E) _ _ (fun s => left C E s.2.1) _ (fun _ k _ => ?_)
    (fun x s n hx h => Law.spends_map.2 (serve_spends C E s.1 x s.2.1 n hx h))
    (fun o s => Law.calls_map.2 (Law.calls_mono (calls_forges C E ..) (Nat.le_add_left ..))) B
  show (C.tries - 0) * 35 + 6 ≤ own C - 0
  unfold own; omega
theorem near (T : Hops.Tools) (B) (v : Gains) (bounds : v.Bounds Sign.Call.isOra B) :
    Near ((tried C E .real Good).chance B) ((tried C E .set Good).chance B)
      (v.freshX 1 (own C) C.tries eCell) (v.freshE 1 (own C) C.tries eCell) := by
  have pass := (T.passes _ _ _ _ _ _ _ _ (toRedraw C E) Sign.Call.isOra isAsk _ (profile C E)).1
    ⟨((holders E).support_nonempty.some, .start, ())⟩ B v (own C) (owned C E B) bounds
  have := T.redraws Bytes Pair Out ((toRedraw C E).run B) (v.under (max · 1) (own C)) C.tries eCell false
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [chance_eq C E false T, chance_eq C E (!false) T] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
end Graupel.Proof.Two.Sign.SetAt
