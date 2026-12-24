import Moulin.Proof.Engine.RunIso
import MoulinUnaided.Carries.Proof.Engine.RunAlone
import MoulinUnaided.Carries.Proof.Engine.RunShape
import MoulinUnaided.Carries.Proof.Engine.RunSwapParts
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {i : ℕ}
  {s : Crs G} {μ : Mode F} {φ : Payoff U α}
theorem ending_lostC {π own back D j} (hφ0 : ∀ f (w : World G) u, w.Sane ρ → (∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) → φ f w u = 0)
    {y : Paused U α} (hy : y.Fit ρ i s (hybridC ρ s π i own back) D j) (kept : Kept G) :
    (if ∃ l ∈ y.a.log, D.Sound l.1 l.2.1 l.2.2 kept then endingC H U ρ i φ kept y else 0) = endingC H U ρ i φ kept y := by
  refine ite_eq_left_iff.2 fun h => ?_
  have hs : y.μ.stops y.a kept := by
    rw [hy.mode]
    refine ⟨hy.leads, fun hS => h ?_⟩
    have hd : y.a.dg.2 ≠ [] := fun hd => by obtain ⟨k, hk, -⟩ := hS; rw [hy.rest hd] at hk; cases hk
    exact ⟨_, if_neg hd, hy.scene ▸ hS⟩
  obtain ⟨b, hb, -⟩ := hy.there
  simp only [endingC, World.after, hs, if_true, hy.str]
  exact (earns_deadC hφ0 (a := { y.a with wait := none }) (hy.sane (.inl none))
    (by simp [World.after, (List.getElem?_eq_some_iff.1 hb).1]) rfl hy.kept _ _).symm
theorem isolatesC : IsolatesC := by
  intro G F α H ρ 𝒜 U event ⟨hG, hρ, _⟩ i back s hs
  let φ : Payoff U α := fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0
  let μ (π : Trapdoor G) : Mode F := hybridC ρ (s.withTrapdoor π) π i (some fun D => D.partyC) back
  refine ⟨Option (Paused U α), (distM H U.init).bind fun r => (plantLaw G).bind fun π =>
    beforeC H U ρ i (s.withTrapdoor π) (μ π) (𝒜 r.1 (s.withTrapdoor π)) .empty r.2, hubAtC H U ρ i, endingC H U ρ i φ,
    ?_, fun y hy => ?_, fun own => ?_⟩
  · rintro a (_ | y)
    · exact zero_le
    · exact earns_le_oneC _ _ _ _ _ _ (fun _ _ _ => by simp only [φ]; split <;> simp) _ _ _
  · obtain ⟨r, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨π, hπ, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨t, ht, hh, hD⟩ := before_supportC hy
    rw [hD]
    exact ⟨⟨hG, ht, hρ t ht, hh, rfl, rings_planted hs hπ⟩, π, rfl⟩
  · rw [solve_eqC, onPlantC, mean_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [mean_bind]
    refine congrArg _ (funext fun π => ?_)
    have hat : hybridC ρ (s.withTrapdoor π) π i own back = (μ π).at i own := by
      simp only [hybridC, Mode.at, μ]
      congr 1
      funext c
      by_cases h : c = i <;> simp [h, Option.filter]
    have hφ0 f (w : World G) u (hw : w.Sane ρ) (h : ∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) : φ f w u = 0 :=
      if_neg fun hp => by obtain ⟨a, ha, hl, hk⟩ := hw.passed i hp.2; rw [h a ha hl] at hk; cases hk
    rw [hat, isolateC (hides_hybridC π i _ back) (fun c hc D j x m k hn => ?_) hφ0 (fun _ _ _ _ _ => rfl)
      (fun D _ r => r.1.1.elim 0 fun kept => if ∃ l ∈ r.1.2, D.Sound l.1 l.2.1 l.2.2 kept then endingC H U ρ i φ kept r.2 else 0)
      (fun _ _ _ _ => rfl) (fun D j o => by rcases o with ⟨_ | kept, l⟩ <;> simp [endingC])
      (fun D j kept y hy => ending_lostC hφ0 hy kept)]
    · refine congrArg _ (funext fun y => ?_)
      rcases y with _ | y
      · rfl
      · have : (hybridC (F := F) ρ (s.withTrapdoor π) π i (some fun D => D.partyC) back).exact i = true := by simp [hybridC]
        rw [Option.elim_some, Option.elim_some, this, worth_scene_run, flows_logged, mean_map]; rfl
    · simp only [hybridC, Option.filter, hc, decide_false, Bool.false_eq_true, if_false, Option.getD_none] at hn
      obtain ⟨k', h⟩ := first_memberC D j x hn
      cases h; rfl
end Moulin.Engine
