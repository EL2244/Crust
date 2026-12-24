import MoulinHelped.LateNames.Proof.SimBase
/-! # From the middle game to the simulator, with late names -/
open Common.Hop
noncomputable section
namespace MoulinHelped.LateNames
open MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup} {g : Oracles}

theorem upLinked_late (hG : G.Ok) (x : Move G) {z z'} (h : UpLinked g z z') :
    UpLinked g (z.1.late Task.plan x, z.2) (z'.1.late Task.plan x, z'.2) := by
  obtain ⟨ds, p₀, p, γ, e0, ⟨W, J, Y, M⟩, e1, e2⟩ := h
  have go := late_goes (ρ := Task.plan) (x := x) W.sane.toTidy fun _ _ => true
  refine ⟨ds, p₀, p, γ, e0, ?_, (congrArg (World.late Task.plan · x) e1).trans (late_put_committed p), e2⟩
  show Paired g { z.1.late Task.plan x with committed := p₀ } z.2.1 ds (z.1.late Task.plan x).committed p γ z'.2.2
  rw [← late_put_committed, late_committed]
  exact ⟨late_well hG W, J.goes go, crowds_congr go.passed ▸ Y, M.goes go.passed⟩
theorem linksL : LinksL := by
  intro G g A hG
  refine val_le_live (h := stepL (midMode g) (tests g)) (h' := stepL (simMode g) (tests g)) (UpLinked g) Void (fun _ _ d => if_pos d)
    (fun x z d r hr => ?_) (fun o z z' h => wins G g z z' o hG h) (fun x z z' F F' h live dead rel => ?_) A _ _
    ⟨[], [], [], ⟨0, 0, [], []⟩, rfl, ⟨(kept_holds G g hG).1, ⟨rfl, nofun, nofun, rfl, nofun⟩,
      ⟨⟨rfl, fun _ _ => rfl⟩, nofun, nofun, ⟨rfl, nofun⟩, nofun⟩, ⟨rfl, nofun⟩⟩, rfl, rfl⟩
  · obtain ⟨c, q, rfl⟩ | e := peek_or x
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact d
    · exact void_stays parts x (z.1.late Task.plan x, z.2) d r (stepP_other (midMode g) (tests g) e _ ▸ hr)
  · obtain ⟨c, q, rfl⟩ | e := peek_or x
    · refine (Up.mean_pure ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure ..).symm)
      have same : z'.2.1.probed g c q = z.2.1.probed g c q := by
        obtain ⟨_, _, _, γ, -, -, -, e⟩ := h
        rw [e, probed_less]
      exact (rel _ _ _ h).trans_eq (congrArg (fun y => F' (y, z')) same.symm)
    · refine (congrArg (avg · F) (stepP_other (midMode g) (tests g) e (z.1.late Task.plan x, z.2))).trans_le (le_of_le_of_eq ?_
        (congrArg (avg · F') (stepP_other (simMode g) (tests g) e (z'.1.late Task.plan x, z'.2)).symm))
      exact link_step parts fronts_holds firsts_holds enters_holds truth kept_holds (says_of saysTags_holds) stores_holds befores
        shortLinks_holds bumps_holds firstMake firstBatch firstHand hG x _ _ F F' (upLinked_late hG x h) live dead rel
end MoulinHelped.LateNames
