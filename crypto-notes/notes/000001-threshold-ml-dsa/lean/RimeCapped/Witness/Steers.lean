import RimeCapped.Witness.ControlLone
import RimeCapped.Witness.AlgebraCombine
/-! # The caller names the set of refined places if the low seeds are not tested -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {gid : Dig}

theorem Runs.refine_lows {a x es o lows} {w w' : Mem ρ} {v : Opened ρ} (g : w.1.gid = some gid) (e : w.1.sessions = [.opened v])
    (lo : every (fun l => (O.C (.low gid l 0)).2) = some lows) (c : Runs O .lows i a x (Common.call (Move.refine 0 0 es)) w o w') :
    ∃ u, w'.1.sessions = [.refined u] ∧ ∀ j, u.kept j = (O.kept a.2 v 0 es lows j).map (·.2) := by
  let v' : Opened ρ := { v with list := fun l => ((O.C (.low gid l 0)).1, (v.list l).2) }
  have e₁ : O.relist .lows (.refine 0 0 es) w.1 = { w.1 with sessions := [.opened v'] } := by simp only [Ora.relist, g, e]; rfl
  have e₂ : O.lows gid v'.list 0 = some lows := (congrArg every (funext fun l => test_bind rfl)).trans lo
  obtain ⟨-, e₃⟩ := Runs.step (m := .refine ..) c e₁ (is_answer_refine O i a x (u := v') (by exact g) rfl _ _)
  simp only [Ora.refine, e₂, Option.bind_some, Option.map_some, State.took, Option.elim, List.set_cons_zero] at e₃
  exact ⟨_, by rw [e₃], fun _ => rfl⟩
theorem ends_steer {e I hi lo v} (S : Steady D 1) (g : ρ.gain lo < ρ.gain hi) (sc : 6 * ρ.m * ρ.score hi + (1536 - 6 * ρ.m) * ρ.score lo ≤ ρ.S0)
    (f : O.Fits) (k : Ends O (without D i .lows) (steer D i gid e I hi lo) v) :
    ∃ u, v.state.sessions = [.refined u] ∧ ∀ j, ∃ k ∈ u.kept j, k.I = I := by
  obtain ⟨l, -, c⟩ := k.wire
  replace f := f.wire .lows
  generalize O.wire .lows = O at c f
  obtain ⟨_, u1, c1, c2⟩ := Runs.bind (O := O) (r := .lows) c
  obtain ⟨_, c1', -⟩ := Runs.map c1
  obtain ⟨-, rfl⟩ := c1'.deal
  obtain ⟨_, u2, c3, c4⟩ := Runs.bind c2
  cases c3.name
  obtain ⟨_, ⟨s3, l3⟩, c5, c6⟩ := Runs.bind c4
  obtain ⟨rfl, rfl, -⟩ := c5.reads (.each fun _ => (Reads.ask _).map _)
  obtain ⟨_, u4, c7, c8⟩ := Runs.bind c6
  obtain ⟨_, c7', -⟩ := Runs.map c7
  obtain ⟨_, c8', -⟩ := Runs.map c8
  obtain ⟨-, fresh, tk, -, ⟨-, k, -⟩ | ⟨b, u, -, -, -, e4⟩⟩ := c7'.begin rfl rfl
  · exact absurd (k.imp (fun k => ⟨_, k⟩) .inl) (S.not_stuck f S.one)
  have lows : every (fun l => (O.C (.low gid l 0)).2) = some fun l => (O.C (.low gid l 0)).2.getD 0 := every_eq_some.2 <| funext fun l => by
    obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (S.low f gid l 0); rw [e]; rfl
  obtain ⟨w, e5, e6⟩ := c8'.refine_lows (gid := gid) (by rw [e4]) (by rw [e4]; rfl) lows
  refine ⟨w, e5, fun j => ?_⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (S.draws.2.1 v.a.2 (u.y j) I (O.C (.draw u.tk 1 j)))
  refine ⟨⟨e, I, (u.y j).1, (u.y j).2 + z⟩, ?_, rfl⟩
  rw [Option.mem_def, e6, Ora.kept, Option.bind_some, places_steer (I := I) _ g sc fun p => ?_, Option.bind_some]
  · simp only [Ora.opened]
    erw [hz]; rfl
  simp only [Ora.opened, low_pad, Pi.sub_apply, Finset.sum_apply]
  ring
theorem steers : Steers := ⟨fun _ _ _ _ _ _ _ _ S g sc => odds_one S.search fun _ f _ k _ c => can_pure.1 c ▸ ends_steer S g sc f k,
  fun _ => ⟨show (if (0 : ZMod 32) = 16 then 1 else 0) < if (16 : ZMod 32) = 16 then 1 else 0 by decide, rfl⟩⟩
end RimeCapped.Wit
