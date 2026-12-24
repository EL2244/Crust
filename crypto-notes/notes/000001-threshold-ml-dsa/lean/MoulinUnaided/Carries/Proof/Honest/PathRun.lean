import MoulinUnaided.Carries.Proof.Honest.Calm
import MoulinUnaided.Carries.Proof.Honest.Copy
import MoulinUnaided.Carries.Proof.Honest.Own
import MoulinUnaided.Carries.Proof.Honest.SmallReach
import MoulinUnaided.Proof.EngineWitness.PathRun
open Moulin.Engine MoulinUnaided.Engine.Witness MoulinUnaided.Layout
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open Shared.Games
open _root_.Common (fixed)
open Moulin.Engine (Task World Form Scene uncell lawD)
open MoulinUnaided.Engine.Witness (Crew plainTape Start)
open MoulinUnaided.Engine.Witness.Calm (keptOfC sharesC)
variable {G : MoulinUnaided.Box.Setup} (z : Engine.Spot → Fp)

variable {z} {σ : Sign → Bool} {t : Engine.Task (eng G)}
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
attribute [local irreducible] Engine.cell uncell Form.on
variable {h : MoulinUnaided.Box.Party G} {D : Scene (eng G)}
theorem lone_fairC (hD : Start D) : Calm.FairC (loneCrew h) D :=
  ⟨ownRC, sums_hold, hD, fun j _ => rangedOf _ j _ (nulls (eng G) j 0 rfl _ (bit_mem j)).1⟩
theorem lone_calmC (hD : Start D) {out} (ho : ((loneCrew h).ran D).1 = some out) :
    (fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOfC (loneCrew h) D out j) else none) ∈
      (honestRunC D 0 fun j => do D.partyC j (← drawn j)).support := by
  have eq := (lone_fairC (h := h) hD).calm_eq (skip := ∅) (by simp) (by simp)
  have c0 := coins_plain (loneCrew h) D rfl
  have go (j) : ((loneCrew h).τ j).GoesC ((loneCrew h).lateC D) j (challenge ((loneCrew h).coins D).2.2) :=
    goes_plainC _ j (by rw [late_c1C, c0]) (late_laneC _ _ c0) (bit_mem j) _ _
  rw [Calm.outcomeC, ho, Option.elim_some, if_pos fun j _ => Calm.pass_of_goesC (go j)] at eq
  rw [liftsC, PMF.mem_support_bind_iff]
  refine ⟨(loneCrew h).τ, by
    rw [lawD_eq]
    exact (mem_support_family _).2 fun j =>
      lawD_eq false (taped j) ▸ (nulls (eng G) j 0 rfl _ (bit_mem j)).1, ?_⟩
  rw [PMF.mem_support_bind_iff]
  exact ⟨(loneCrew h).c, PMF.mem_support_uniformOfFintype _,
    (congrArg (_ ∈ PMF.support ·) eq).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
end Moulin.Proof.Wit
