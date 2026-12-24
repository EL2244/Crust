import MoulinHelped.Proof.KeyConsistency.StepLatePlantAll
import MoulinHelped.Proof.Simulation.Settle
noncomputable section
namespace MoulinHelped.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

theorem mode0_plain : (mode' Task.plan (later G g) true World.ideal0 G.maxRuns).Plain where
  table _ := rfl
  dith _ _ := rfl
  takes _ _ _ := rfl
  enter := rfl
  after := rfl

theorem well_plant (ok : G.Ok) {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) (n : ℕ → Omega) :
    Well (z.plant n).1 g (z.plant n).2.1 ds :=
  well_plant' ok hw n

theorem step_well_of (parts : Parts) (fronts : Fronts) (firsts : Firsts) (kept : Kept') (ok : G.Ok) (x : Move G) (z : Upst G)
    {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) :
    ∀ r ∈ (upStep0 g x z).support, r.2.2.2 = false → ∃ ds, Well r.2.1 g r.2.2.1 ds := by
  intro r hr hl
  obtain ⟨kF, kP, -, kA⟩ := (kept G g ok).2 z.1 z.2.1 ds hw
  have kE := fun (w : World G) (ds : List (Due G)) (h : Well w g z.2.1 ds) => ((kept G g ok).2 w z.2.1 ds h).2.2.1
  have e : upStep0 g x z = step Task.plan (mode' Task.plan (later G g) true World.ideal0 G.maxRuns) x (z.1, z.2) := rfl
  rw [e, (parts G).1 _ _ x z.1 z.2 mode0_plain] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  have hfy := (fronts G z.1 _ x ok hw.sane).2 y hy
  cases y with
  | said rep w' =>
    have hr' : r = (rep, w', z.2) := (PMF.mem_support_pure_iff _ _).1 hr
    subst hr'
    exact ⟨ds, kF w' hfy.1 hfy.2.1⟩
  | late y f =>
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨q', hq', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hq
    exact ⟨ds, kA y (fun _ => drawWideMask) State.padded (fits_padded g) q' hq'⟩
  | pass w' a κ f =>
    obtain ⟨I, hP⟩ := hfy
    have hI := hP.run.2.2
    have hK := kP w' a κ I hP
    change r ∈ (a.transcript.sid.elim _ _ : PMF _).support at hr
    rw [hI] at hr
    obtain ⟨q, hq, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨q', hq', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨q'', hq'', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hq'
    by_cases hl0 : (z.1.committed.lookup I).isSome = true
    · rw [if_pos hl0] at hK
      rw [hP.grows.passed, if_pos hl0] at hq
      have hq1 : q = (w', z.2) := (PMF.mem_support_pure_iff _ _).1 hq
      subst hq1
      exact ⟨ds, kE w' ds hK.well a κ I (fun _ => drawWideMask) State.padded hK q'' hq''⟩
    · rw [if_neg hl0] at hK
      rw [hP.grows.passed, if_neg hl0] at hq
      obtain ⟨q0, hq0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hq
      simp only [mode'] at hq0
      by_cases hs : World.Sound Task.plan w' a.transcript
      · rw [if_neg (by simp [hs])] at hq0
        have owes : w'.Owes ds := by
          have o := hw.owes
          unfold World.Owes at o ⊢
          rw [hP.grows.passed]
          exact o.imp fun {D y} h => ⟨h.1, hP.grows.pays D h.2⟩
        have sane : ∀ v, (w'.with I v).Sane Task.plan := by
          have := hP.sane; rw [if_neg hl0] at this; exact this
        obtain ⟨-, -, hn, -⟩ := firsts G w' ds a κ I z.2.1 ok sane owes hP.run.1 hP.run.2.1 hI
        rw [if_pos hn] at hq0
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hq0
        obtain ⟨aim, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
        obtain ⟨π, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
        have hv' : v = w'.added a κ aim π := (PMF.mem_support_pure_iff _ _).1 hv
        subst hv'
        have hR := hK hs aim π 0
        have e2 : (w'.added a κ aim π + fun j => Pi.single Output.wideMask ((0 : Party G → MoulinMajority.Vals) j)) = w'.added a κ aim π := by
          funext j; simp
        rw [e2] at hR
        exact ⟨ds ++ [w'.due a κ z.2.1], kE _ _ hR.well a κ I (fun _ => drawWideMask) State.padded hR q'' hq''⟩
      · rw [if_pos (by simp [hs])] at hq0
        have hq1 := (PMF.mem_support_pure_iff _ _).1 hq0
        subst hq1
        exact absurd hl (by simp [later] at *)

end MoulinHelped.Key
