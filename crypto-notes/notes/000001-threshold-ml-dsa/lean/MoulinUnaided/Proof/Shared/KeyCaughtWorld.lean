import Moulin.Proof.Majority.Roster.FourGiveCatch
import MoulinUnaided.Proof.Shared.KeyPlan
import MoulinUnaided.Proof.Shared.RedrawGate
open Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Engine.Shared.Redraw
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Caught
open Classical Finset Moulin.Engine.Redraw MoulinUnaided.Engine.Shared.Redraw
open Moulin.Engine.Maj (Curved veils)
open Moulin.Engine.Maj.Marked (curved_off veils_congr mem_veils)
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u : Secrets}
  {w w' : World G} {x : Move F}

def Tenth (ρ : Rules G) : Prop := ∀ (a : Account G) u out, a.L = ρ.lay a.t → a.Ok out → (honest a.t.old).head? = some a.h →
  a.lo none = 0 → a.Agrees u u → ∀ r ∈ a.t.to, Curved r (said a.last.g (a.zero u)) fun j => said a.last.g (a.holds u j)
theorem moves_sim (h : Engine.Shared.Moves ρ S (Engine.Shared.hybrid ρ S π ρ.nb) x w w') : Engine.Shared.Moves ρ S (Engine.Shared.Redraw.mode ρ S π ρ.nb u false) x w w' := by
  cases h with
  | stay => exact .stay _ _
  | @start _ j t y z h1 h2 h3 =>
    have lt : w.runs.length < ρ.nb := h1.2.2.1
    have e1 : (Engine.Shared.Redraw.mode (F := F) ρ S π ρ.nb u false).exact w.runs.length = (Engine.Shared.hybrid (F := F) ρ S π ρ.nb).exact w.runs.length := by
      simp [Engine.Shared.hybrid, lt]
    have e2 : (Engine.Shared.Redraw.mode (F := F) ρ S π ρ.nb u false).code w.runs.length = (Engine.Shared.hybrid (F := F) ρ S π ρ.nb).code w.runs.length := by
      simp [Engine.Shared.hybrid, Option.filter, lt.ne]
    refine Engine.Shared.Moves.start (μ := Engine.Shared.Redraw.mode ρ S π ρ.nb u false) h1 (e1 ▸ h2) ?_
    unfold Mode.steps at h3 ⊢
    rwa [e2]
  | reply h1 h2 h3 h4 h5 => exact Engine.Shared.Moves.reply (μ := Engine.Shared.Redraw.mode ρ S π ρ.nb u false) h1 h2 h3 h4 h5
  | refuse h1 h2 => exact .refuse h1 h2
  | audit h1 h2 => exact .audit h1 h2
  | four h1 h2 h3 h4 => exact .four h1 h2 h3 h4
  | pass h1 h2 h3 h4 h5 => exact .pass h1 h2 h3 h4 h5
variable (hG : G.Ok) (h : Engine.Shared.Reach ρ S (Engine.Shared.Redraw.mode (F := F) ρ S π i u false) w)
include hG h
theorem hit_stays (hm : Engine.Shared.Moves ρ S (Engine.Shared.Redraw.mode ρ S π i u false) x w w') (hit : Hit ρ veils S w) : Hit ρ veils S w' := by
  obtain ⟨d, r, hr, g, hg, veil⟩ := hit
  obtain ⟨-, k1, k2⟩ := Engine.Shared.Redraw.points_stay h hm (Engine.Shared.Redraw.ready_of_four h hG hg)
  refine ⟨d, r, hr, g, four_stays hm hg, ?_⟩
  rwa [veils_congr k1 fun j hj => k2 j ?_]
  rw [Task.new, Option.mem_def.1 hr]; exact hj
theorem hit_of_gate (hT : Tenth ρ) {c a κ out} (ha : AtGate w c a) (hk : a.kept = some κ) (ho : κ.out = some out)
    (off : (w.past ρ (S a.dg.1) a κ).Off) : Hit ρ veils S w := by
  rw [(boxed_eq h ha hk).1] at off
  obtain ⟨r, hr, off⟩ := off
  have hr' : a.dg.1.to = some r := hr
  have tenth := hT _ _ out rfl (Engine.Shared.Redraw.past_ok hG h ha hk ho) ha.2.1 rfl (Engine.Shared.Redraw.keeps_self hG h ha) r hr
  obtain ⟨hb, g, -⟩ := (Engine.Shared.Redraw.ended h ha.1 hk).four (by simp [hr'])
  have e1 : (upto a.dg (before a.dg.1)).near.1 = a.dg.1 := Digest.near_fst _
  have e2 : (upto a.dg (before a.dg.1)).near.rid.near = a.dg.rid.near := by
    rw [Digest.near_rid_near, rid_upto (by unfold before; omega) hb.le]
  refine ⟨_, r, by rw [e1]; exact hr, κ.h.g, g, ?_⟩
  rw [World.points_of_near e2, e1, ← Engine.Shared.Redraw.holds_eq h ha hk hr', ← past_last (ρ := ρ) (s := S a.dg.1) (w := w) hk]
  exact mem_veils (fun c => off (curved_off _ _ hr c)) tenth
end MoulinUnaided.Whole.CrsLayer.Caught
