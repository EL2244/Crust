import MoulinUnaided.Carries.Proof.EngineWire.Core
import MoulinUnaided.Proof.EngineWire.IdealEarly
/-! # A row may be read early -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
attribute [local irreducible] Early
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} {ρ : Rules G} {L : Limits} {s : Crs G} {K : After F α} {q : ℕ × ℕ × Prop}
set_option maxRecDepth 4000 in
theorem early_lateC (n e i d c w) (z : Tables Γ) : Early matrix q fun T => lateC ρ s L K n e i d c (w, z, T) := by
  unfold lateC
  dsimp only
  refine .pre _ fun d => .pre _ fun v => .pre _ fun u => Early.swap
    (f := fun u T => (fun r => (r.1, (d.1.2, d.2), { z with toss := r.2 }, T)) <$>
      sample (Tosses.opening (P := Γ.plan) (n, e) i _ c (mix e d.1.1 v) u z.toss)) ?_ fun u => .none _ _ _ _
  split_ifs
  exacts [swaps_plant _ _ _, .pure _]
set_option maxRecDepth 4000 in
theorem early_hybC (x : Op F ⊕ Prim Γ) (w) (z : Tables Γ) : Early matrix q fun T => hybC ρ s L K x (w, z, T) := by
  have op (x : Op F) : Early matrix q fun T => (fun r => (r.1.1, (r.1.2, r.2), z, T)) <$> (ofCoins (plainC ρ s x w.1)).serve K.around w.2 :=
    .none _ _ _ _
  have pr (x : Prim Γ) : Early (Q := K.Z) (R := K.V) matrix q fun T => (fun r => (r.1, w, r.2, T)) <$> sample (tables x z) :=
    .none _ _ _ _
  rcases x with (x | _ | ⟨j, t, W⟩ | ⟨c, r, held, v, y⟩ | ⟨c, v⟩) | x
  · exact op (.base x)
  · exact op .look
  · have e : (fun T => hybC ρ s L K (.inl (.start j t W)) (w, z, T)) = fun T => sample (cited s L t T) >>= fun y =>
        (fun r => (r.1.1, (r.1.2, r.2), z, y.2)) <$> (ofCoins (plainC ρ s (.start j t y.1) w.1)).serve K.around w.2 := funext fun _ => rfl
    rw [e]
    have op' (W : Party G → Matrix) : Early matrix q fun T => (fun r : (Option (Said G) × World G) × K.σ => (r.1.1, (r.1.2, r.2), z, T)) <$>
        (ofCoins (plainC ρ s (.start j t W) w.1)).serve K.around w.2 := .none _ _ _ _
    exact Early.swap (swaps_cited t) op'
  · exact op (.step c r held v y)
  · exact op (.pass c v)
  rcases x with _ | _ | _ | _ | (x | ⟨s, j⟩ | ⟨⟨n, e⟩, i, d⟩ | ⟨s, d, r⟩) | _
  case reveal =>
    show Early _ _ fun T => match z.toss.vowed ((n, e), i) with
      | some (c, none) => lateC ρ s L K n e i d c (w, z, T)
      | _ => (fun r => (r.1, w, r.2, T)) <$> sample (tables (.toss (.reveal (n, e) i d)) z)
    split
    exacts [early_lateC _ _ _ _ _ _ _, pr _]
  all_goals exact pr _
theorem early_serveC (p : Code F Γ β) (w) (z : Tables Γ) : Early matrix q fun T => p.serve (hybC ρ s L K) (w, z, T) := by
  induction p generalizing w z with
  | ret a => exact .none (pure ()) (fun _ => a) (fun _ => w) fun _ => z
  | draw l f ih => exact .pre (sample l) fun b => ih b w z
  | ask x f ih => exact (early_hybC x w z).bind fun b w z => ih b w z
end MoulinUnaided.EngineWire
