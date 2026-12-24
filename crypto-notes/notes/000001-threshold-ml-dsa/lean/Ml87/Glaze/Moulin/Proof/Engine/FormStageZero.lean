import Ml87.Glaze.Moulin.Proof.Engine.FormStageHard
import Ml87.Glaze.Moulin.Proof.Engine.FormStageLate
-- A copy of `Moulin.Proof.Engine.FormStageZero`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] poly co onCo family elt hidden Hidden.hint Scene.exchange Scene.products Scene.middle Scene.finish
  Scene.rest Scene.weigh Scene.J Scene.dot Scene.proj Scene.values uncell cell near cut pos cen challenge moved tau Scene.map
  Scene.b Scene.first covers toss opening Scene.dealing Scene.back Scene.η Scene.ct Common.Coin.unif nth Form.on Scene.pairs
attribute [local irreducible] Ops.run Ops.whole Accepts flat Scene.formed fromHidden secrets drawn Alike

def stageSamples (w : Part G → O) (e : Relation G → O) (e0 e1 : Fin 1 → O) (nz : Fin 176 → O) : Field G → O
  | .line (.ua i c) => D.plain w (.ua i c) + e (.ua i c)
  | .line (.ub g) => D.plain w (.ub g) + e (.ub g)
  | .kb r => Γ • (w .sk) - D.s.ka r * w .uk + e1 r
  | .ka r => D.s.ka r * w .sk + e0 r
  | .ct k => D.s.a k * w .sk + (q : ℤ) • nz k
  | _ => 0
theorem staged_eq (x : FirstDraws G) : staged 0 D j x = (do
    let r ← .lift (secrets j (.around 3.2 0))
    let e0 ← .lift (drawList 1 1 (.around 3.2 0)); let e1 ← .lift (drawList 1 1 (.around 3.2 0))
    let nz ← .lift (drawList 176 1 (.around 3.2 0))
    let _ : Field G → O ← .lift flat
    D.formed (stageSamples D r.1 r.2 e0 e1 nz) j x) := by
  unfold staged
  refine bind_congr ?_
  rintro ⟨w, e⟩
  refine bind_congr fun e0 => bind_congr fun e1 => bind_congr fun nz => bind_congr fun u =>
    congrArg (fun y => D.formed y j x) (funext fun f => ?_)
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _
  case line.ua | line.ub | ct | ka | kb => exact if_pos (by decide)
  all_goals exact Eq.trans (b := 0) rfl rfl
section
variable (gb : Fin 2 → O) (e0 e1 : Fin 1 → O)
theorem eight_zero : eight gb e0 e1 0 = nth gb (0 : Fin 4) := if_pos (by decide)
theorem eight_one : eight gb e0 e1 1 = nth gb (1 : Fin 4) := if_pos (by decide)
theorem eight_e0 (r : Fin 1) : nth (eight gb e0 e1) (2 + r) = e0 r := by
  fin_cases r <;> simp [nth, eight]
theorem eight_e1 (r : Fin 1) : nth (eight gb e0 e1) (3 + r) = e1 r := by
  fin_cases r <;> simp [nth, eight]
theorem stage_hard (gc : Fin 44 → O) (gk : Fin 86 → O) (nz : Fin 176 → O) :
    stageSamples D (coverW gk (part j (nth gb ·) gc)) (coverE gk (noise j gc)) e0 e1 nz =
      hardSamples D j nz (eight gb e0 e1) gc := by
  have hs : coverW gk (part j (nth gb ·) gc) .sk = eight gb e0 e1 0 := (eight_zero gb e0 e1).symm
  have hu : coverW gk (part j (nth gb ·) gc) .uk = eight gb e0 e1 1 := (eight_one gb e0 e1).symm
  have hs' : part j (eight gb e0 e1) gc .sk = eight gb e0 e1 0 := rfl
  have hu' : part j (eight gb e0 e1) gc .uk = eight gb e0 e1 1 := rfl
  have hr (i e) : coverW gk (part j (nth gb ·) gc) (.rk i e) = part j (eight gb e0 e1) gc (.rk i e) := rfl
  funext f
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _
  case line.ua | line.ub => simp only [stageSamples, hardSamples, Scene.plain, coverE, hs, hu, hs', hu', hr]
  case ct | ka | kb => simp only [stageSamples, hardSamples, hs, hu, eight_e0, eight_e1]
  all_goals exact Eq.trans (b := 0) rfl rfl
end
theorem loose_law : (lawD true (drawn j)).map (·.loose) = lawD (G := G) true drawLoose := by
  have drop {α β : Type} (p : PMF α) (p' : PMF β) : (p.bind fun _ => p') = p' := PMF.bind_const p p'
  rw [drawn_law]
  simp only [lawD_bind, lawD_pure, PMF.map_bind, PMF.pure_map, full, sec, drop, PMF.bind_pure]
theorem hard_lists {α : Type} (f : (Field G → O) → Steps G α) : Alike (do
      let r ← .lift (secrets j (.around 3.2 0))
      let e0 ← .lift (drawList 1 1 (.around 3.2 0)); let e1 ← .lift (drawList 1 1 (.around 3.2 0))
      let nz ← .lift (drawList 176 1 (.around 3.2 0))
      f (stageSamples D r.1 r.2 e0 e1 nz)) (do
      let c ← .lift (drawList 44 16 (.around 3.2 0)); let b ← .lift (drawList 4 1 (.around 3.2 0))
      let n ← .lift (drawList 176 1 (.around 3.2 0))
      f (hardSamples D j n b c)) := by
  have ql k d := quiet_drawList (G := G) k d (.around 3.2 0)
  refine (Alike.law (((ql 2 1).bind fun gb => (ql 44 16).bind fun gc => (quiet_drawCover _).bind fun gk => .pure _))
    (quiet_secrets j _) id (by rw [PMF.map_id]; exact (secrets_law j _).symm) _).symm.trans ?_
  simp only [lift_bind', lift_pure', bind_assoc, pure_bind, id, stage_hard]
  refine (Alike.swap (quiet_lift (ql 2 1)) _ _).trans ((Alike.refl _).bind fun c => ?_)
  refine ((Alike.refl _).bind fun gb => Alike.drop (quiet_drawCover _) _).trans ?_
  refine Alike.trans (Alike.of_eq ?_) (Alike.law ((ql 2 1).bind fun gb => (ql 1 1).bind fun e0 => (ql 1 1).bind fun e1 =>
    .pure (eight gb e0 e1)) (ql 4 1) id (by rw [PMF.map_id]; exact eight_law _) _)
  simp only [lift_bind', lift_pure', bind_assoc, pure_bind, id]
theorem stage_zero : Alike (whole D j (staged 0)) (game D j true true true) := by
  have ql k d := quiet_lift (quiet_drawList (G := G) k d (.around 3.2 0))
  unfold whole game sourceN sourceB sourceC source
  simp only [staged_eq, formed_eq, if_true, bind_assoc, pure_bind, Nat.cast_one, one_smul, whole_from]
  refine (Alike.law (quiet_drawn j) quiet_drawLoose (·.loose) (loose_law j) fun loose => do
    let r ← .lift (secrets j (.around 3.2 0))
    let e0 ← .lift (drawList 1 1 (.around 3.2 0)); let e1 ← .lift (drawList 1 1 (.around 3.2 0))
    let nz ← .lift (drawList 176 1 (.around 3.2 0))
    let _ : Field G → O ← .lift flat
    let n ← hidden (fun _ : Fin 176 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004]
    let b ← hidden (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035]
    let c ← hidden (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035]
    fromHidden D j n b c (stageSamples D r.1 r.2 e0 e1 nz) loose).trans ?_
  refine ((Alike.refl _).bind fun loose => ((Alike.refl _).bind fun r => (Alike.refl _).bind fun e0 =>
    (Alike.refl _).bind fun e1 => (Alike.refl _).bind fun nz => Alike.drop quiet_flat _).trans (hard_lists D j fun y => do
    let n ← hidden (fun _ : Fin 176 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004]
    let b ← hidden (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035]
    let c ← hidden (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035]
    fromHidden D j n b c y loose)).trans ?_
  refine (Alike.pull (quiet_hidden _ _ _ _) _ fun loose => Alike.pull (quiet_hidden _ _ _ _) _ fun c =>
    Alike.pull (quiet_hidden _ _ _ _) _ fun b => Alike.swap (ql 176 1) _ _).trans ((Alike.refl _).bind fun hn => ?_)
  refine (Alike.pull (ql 176 1) _ fun loose => Alike.pull (ql 176 1) _ fun c => Alike.swap (ql 4 1) _ _).trans
    ((Alike.refl _).bind fun n => ?_)
  refine (Alike.pull (quiet_hidden _ _ _ _) _ fun loose => Alike.pull (quiet_hidden _ _ _ _) _ fun c =>
    Alike.swap (ql 4 1) _ _).trans ((Alike.refl _).bind fun hb => ?_)
  refine (Alike.pull (ql 4 1) _ fun loose => Alike.swap (ql 44 16) _ _).trans ((Alike.refl _).bind fun b => ?_)
  refine (Alike.pull (quiet_hidden _ _ _ _) _ fun loose => Alike.swap (ql 44 16) _ _).trans ((Alike.refl _).bind fun hc => ?_)
  exact Alike.swap (quiet_lift quiet_drawLoose) _ _
end Moulin.Engine.Hiding
