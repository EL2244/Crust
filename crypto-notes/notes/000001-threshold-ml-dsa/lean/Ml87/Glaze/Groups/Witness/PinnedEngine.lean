import Ml87.Glaze.Groups.Statement.PinnedEngine
import Ml87.Glaze.Groups.Proof.Engine.Forms
import Ml87.Glaze.Moulin.Proof.Engine.RedrawLogRun
-- A copy of `Glaze.Joined.Witness.PinnedEngine` for keys on small groups.
/-! # The joined form on small groups: the engine serves honest members beside corrupt ones -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Pinned
open Common hiding Vec
open Classical
open Finset hiding image

theorem net_eq [Cap] {Γ : Setting} {C r bad} (x : Net Γ C) (z : (engine Γ C r).State) : (engine Γ C r).net bad x z =
    (carried r z.1 (Moulin.Engine.real (rules r) z.1) (stored r z.1) (fun _ _ l => l) x z.2.1 z.2.2.2.1 z.2.2.2.2).map fun y => (y.1, z.1, y.2.1, z.2.2.1, y.2.2) := by
  have e := law_carry r z.1 (Moulin.Engine.real (rules r) z.1) (stored r z.1) (fun _ _ l => l) x z.2.1 z.2.2.2.1 z.2.2.2.2
  refine (congrArg (PMF.map _) (Eq.trans (congrArg (lawWith · _ _) (funext₂ fun x u => ?_)) e)).trans (PMF.map_comp ..)
  cases x; exacts [play_eq .., rfl]
theorem map_pure {α β : Type} (f : α → β) (a : α) : PMF.map f (pure a) = pure (f a) := PMF.pure_map f a
theorem const_map {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = pure b := PMF.map_const p b
theorem serves : Serves := by
  intro _ Γ C r S
  refine ⟨⟨rfl, fun t a b => ⟨⟨a, b⟩, congrArg (Request.layout _ · _) (eq_true ⟨a, b⟩)⟩⟩, fun bad z T n j hj few room y hy => ?_, fun bad z id c hc a ha s t ok => ?_, fun bad z id i hi => ⟨?_, ?_, ?_⟩⟩
  · rw [net_eq] at hy
    have go : z.2.2.2.1.Starts (rules r) j ⟨.batch T 0 n 4⟩ :=
      ⟨⟨nofun, fun _ _ => by simp [Moulin.Engine.Setup.on], few, le_rfl, by norm_num, dvd_rfl⟩, by simpa [Moulin.Engine.Task.new, Moulin.Engine.Task.to, Moulin.Engine.Task.old] using hj, room, fun c => nomatch c.2⟩
    simp only [carried, acted, if_pos go, settled, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hy
    obtain ⟨_, ⟨_, ⟨x, -, _, ⟨w, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
    simp [Moulin.Engine.Redraw.after_eq, Moulin.Engine.World.push]
  · have ha : z.2.2.2.1.runs[c]? = some a := ha
    rw [net_eq]
    simp only [carried, ha, Option.elim_some, if_pos (show Seats z.2.1 id c a from ⟨hc, s, t, ok⟩), PMF.pure_map, Desk.sit, Function.update_self]; rfl
  · intro t ht c hc a ha q
    simp only [Option.mem_def] at ht hc ha q
    simp [S, hi, ht, hc, ha, q, map_pure]
  · intro c hc l hl x tn
    simp only [Option.mem_def] at hc hl
    cases x <;> first | exact tn.elim | obtain ⟨rfl, n⟩ := tn
    all_goals simp only [S, if_neg hi, hc, hl, n, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, if_true, Function.update_self, and_self, PMF.map_comp, Function.comp_def, const_map]
  · intro l hl v hv ⟨e, he, told⟩
    simp only [Option.mem_def] at hl
    simp only [S, if_neg hi, hl, Option.bind_eq_bind, Option.bind_some, map_pure, Option.isSome_bind]
    refine congrArg pure ?_
    generalize f : List.find? _ _ = o
    cases o with
    | some => rfl
    | none => exact absurd (decide_eq_true ⟨v, hv, told⟩) (List.find?_eq_none.1 f e he)
theorem servesWired : ServesWired := by
  intro _ Γ C Φ r S
  refine ⟨fun bad z j T n => ?_, fun bad z id c hc a ha s t ok => ?_, fun bad z id i hi => ⟨?_, ?_, ?_⟩⟩
  · simp only [S, Wire.Net.carry, lawWith_map, lawWith_call, PMF.map_comp]; exact PMF.map_id _
  · have ha : z.2.1.runs[c]? = some a := ha
    simp only [S, Wire.Net.carry, ha, Option.elim_some, PMF.map_comp]
    rw [if_pos ⟨hc, s, t, ok⟩]
    simp only [lawWith_map, lawWith_call, map_pure, Function.comp_def, Function.update_self]
  · intro t ht c hc a ha q
    simp only [Option.mem_def] at ht hc ha q
    simp [S, hi, ht, hc, ha, q, map_pure]
  · intro c hc l hl x tn
    simp only [Option.mem_def] at hc hl
    cases x <;> first | exact tn.elim | obtain ⟨rfl, n⟩ := tn
    all_goals simp only [S, if_neg hi, hc, hl, n, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, if_true, Function.update_self, and_self, Wire.feed, lawWith_map, lawWith_call, PMF.map_comp, Function.comp_def, const_map]
  · intro l hl v hv ⟨e, he, told⟩
    simp only [Option.mem_def] at hl
    simp only [S, if_neg hi, hl, Option.bind_eq_bind, Option.bind_some, map_pure, Option.isSome_bind]
    refine congrArg pure ?_
    generalize f : List.find? _ _ = o
    cases o with
    | some => rfl
    | none => exact absurd (decide_eq_true ⟨v, hv, told⟩) (List.find?_eq_none.1 f e he)

end Glaze.Game.Joined.OnEngine.Pinned
