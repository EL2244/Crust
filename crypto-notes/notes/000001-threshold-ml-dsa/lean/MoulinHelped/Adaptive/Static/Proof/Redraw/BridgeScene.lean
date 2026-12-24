-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.BridgeScene`.
import MoulinHelped.Adaptive.Static.Proof.PostPlan
import MoulinHelped.Adaptive.Static.Proof.Redraw.After
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Later
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {z : World G} {b : PrepRun G} {X : Scene G} {ω : Draw G}

theorem total_congr {s : Finset (Party G)} {f : ℕ} {v v' : Party G → OutputShares} (h : ∀ j ∈ s \ G.corrupt, v j = v' j) :
    secretOf s f v = secretOf s f v' := by
  unfold secretOf MoulinMajority.through
  exact sum_congr rfl fun j hj => by rw [h j ((Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)))]
theorem honest_old {t : Task G} {j : Party G} (h : j ∈ t.parties \ G.corrupt) : j ∈ t.honest :=
  mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 h).1, (mem_sdiff.1 h).2⟩
theorem honest_new {t : Task G} {j : Party G} (h : j ∈ t.receivers \ G.corrupt) : j ∈ t.honest :=
  mem_sdiff.2 ⟨mem_union_right _ (mem_sdiff.1 h).1, (mem_sdiff.1 h).2⟩
variable (ρ z b X ω) in
structure Shows : Prop where
  dg : X.d = b.transcript
  plan : X.P = ρ b.transcript.task
  holds : z.holds b.transcript = X.holds ω
  mates : ∀ j ∈ b.transcript.task.honest, (z.peerRun b.transcript j).isSome
  doomed : z.Doomed b.transcript ↔ X.Doomed
  leads : b.transcript.task.IsLeader X.h
  pads : z.pads b.transcript = X.pads
variable (h : Shows ρ z b X ω)
include h
theorem Shows.points : z.points ρ b.transcript = X.points ω := by
  funext x j; rw [World.points, Scene.points, h.holds, h.dg, h.plan]
theorem Shows.pointsK : z.pointsK b.transcript = X.pointsK ω := by
  funext x j; rw [World.pointsK, Scene.pointsK, h.holds, h.dg]
theorem Shows.dealt : z.dealt ρ b.transcript = X.dealt ω := by
  funext x; rw [World.dealt, Scene.dealt, h.points, h.dg]
theorem Shows.sound : z.Sound ρ b.transcript ↔ X.Sound ω := by
  simp only [World.Sound, Scene.Sound, h.points, h.pointsK, h.dealt, h.dg, h.plan]
theorem Shows.merge : z.merge ρ b.transcript = X.merge ω := by
  funext x; unfold World.merge Scene.merge; rw [h.dealt, h.dg, h.plan]
theorem Shows.totals : z.secrets b X.κ = X.totals ω := by
  have e (j) (hj : j ∈ b.transcript.task.honest) : (z.peerRun b.transcript j).elim 0 (fun a => X.κ.out j (z.own a)) = X.κ.out j (X.holds ω j) := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h.mates j hj)
    rw [← h.holds, holds_mate ha, ha]; rfl
  funext x
  simp only [World.secrets, Scene.totals, h.dg]
  rw [total_congr fun j hj => e j (honest_new hj), total_congr fun j hj => e j (honest_old (sdiff_subset_sdiff (Task.holders_subset _) subset_rfl hj))]
theorem Shows.added : z.added b X.κ = X.added ω := by
  funext aim π j; rw [World.added, Scene.added, h.totals, h.dg, h.pads]
theorem Shows.mq : z.mq ρ b X.κ X.h = X.mq ω := by
  have others (c) : z.otherDithers b.transcript X.h c = X.others ω c := by
    rw [World.otherDithers, Scene.others, h.dg, ← h.holds]
    refine sum_congr rfl fun i _ => ?_
    unfold World.holds
    cases z.peerRun b.transcript i <;> rfl
  funext τ x δ k; simp only [World.mq, Scene.mq, h.totals, h.holds, h.dg, h.plan, others]
theorem Shows.redrawK : z.redrawK ρ b X.κ = X.redrawK ω := by
  have lead : (b.transcript.task.holders \ G.corrupt).min = some X.h := h.leads
  unfold World.redrawK Scene.redrawK Scene.MetK Scene.packAim Scene.mergeK Scene.values
  dsimp only
  rw [h.dg, lead, h.pointsK]
  refine bind_congr fun x => bind_congr fun u => bind_congr fun δ => congrArg pure (funext fun y => funext fun k => ?_)
  cases y <;> simp only [h.mq]
theorem Shows.redraw : z.redraw ρ b X.κ = X.redraw ω := by
  have lead : (b.transcript.task.holders \ G.corrupt).min = some X.h := h.leads
  unfold World.redraw Scene.redraw
  dsimp only
  rw [h.redrawK, h.dg, h.plan, lead, h.merge]
  refine if_congr Iff.rfl rfl (if_congr Iff.rfl (congrArg (PMF.map · _) (funext fun u => funext fun x => ?_)) ?_)
  · cases x <;> simp only [Scene.handAim, h.totals, h.doomed]
  · rcases (ρ b.transcript.task).trace b.transcript with _ | ⟨out, seen, γ⟩
    · exact Eq.refl _
    · dsimp only
      refine bind_congr fun x => bind_congr fun u => bind_congr fun δ => congrArg pure (funext fun y => funext fun k => ?_)
      cases y <;> simp only [Scene.runAim, h.mq, h.dg]
end MoulinHelped.Adaptive.Later
