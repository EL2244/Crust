import Ml87.Glaze.Moulin.Proof.Engine.RunAlone
-- A copy of `Moulin.Proof.Engine.RunIso`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {i : ℕ}
  {s : Crs G} {μ : Mode F} {φ : Payoff U α}
theorem ending_lost {π own back D j} (hφ0 : ∀ f (w : World G) u, w.Sane ρ → (∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) → φ f w u = 0)
    {y : Paused U α} (hy : y.Fit ρ i s (hybrid ρ s π i own back) D j) (kept : Kept G) :
    (if ∃ l ∈ y.a.log, D.Sound l.1 l.2.1 l.2.2 kept then ending H U ρ i φ kept y else 0) = ending H U ρ i φ kept y := by
  refine ite_eq_left_iff.2 fun h => ?_
  have hs : y.μ.stops y.a kept := by
    rw [hy.mode]
    refine ⟨hy.leads, fun hS => h ?_⟩
    have hd : y.a.dg.2 ≠ [] := fun hd => by obtain ⟨k, hk, -⟩ := hS; rw [hy.rest hd] at hk; cases hk
    exact ⟨_, if_neg hd, hy.scene ▸ hS⟩
  obtain ⟨b, hb, -⟩ := hy.there
  simp only [ending, World.after, hs, if_true, hy.str]
  exact (earns_dead hφ0 (a := { y.a with wait := none }) (hy.sane (.inl none))
    (by simp [World.after, (List.getElem?_eq_some_iff.1 hb).1]) rfl hy.kept _ _).symm
theorem isolates : Isolates := by
  intro G F α H ρ 𝒜 U event ⟨hG, hρ, _⟩ i back s hs
  let φ : Payoff U α := fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0
  let μ (π : Trapdoor G) : Mode F := hybrid ρ (s.withTrapdoor π) π i (some fun D => D.party) back
  refine ⟨Option (Paused U α), (distM H U.init).bind fun r => (plantLaw G).bind fun π =>
    before H U ρ i (s.withTrapdoor π) (μ π) (𝒜 r.1 (s.withTrapdoor π)) .empty r.2, hubAt H U ρ i, ending H U ρ i φ,
    ?_, fun y hy => ?_, fun own => ?_⟩
  · rintro a (_ | y)
    · exact zero_le
    · exact earns_le_one _ _ _ _ _ _ (fun _ _ _ => by simp only [φ]; split <;> simp) _ _ _
  · obtain ⟨r, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨π, hπ, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨t, ht, hh, hD⟩ := before_support hy
    rw [hD]
    exact ⟨⟨hG, ht, hρ t ht, hh, rfl, rings_planted hs hπ⟩, π, rfl⟩
  · rw [solve_eq, onPlant, mean_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [mean_bind]
    refine congrArg _ (funext fun π => ?_)
    have hat : hybrid ρ (s.withTrapdoor π) π i own back = (μ π).at i own := by
      simp only [hybrid, Mode.at, μ]
      congr 1
      funext c
      by_cases h : c = i <;> simp [h, Option.filter]
    have hφ0 f (w : World G) u (hw : w.Sane ρ) (h : ∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) : φ f w u = 0 :=
      if_neg fun hp => by obtain ⟨a, ha, hl, hk⟩ := hw.passed i hp.2; rw [h a ha hl] at hk; cases hk
    rw [hat, isolate (hides_hybrid π i _ back) (fun c hc D j x m k hn => ?_) hφ0 (fun _ _ _ _ _ => rfl)
      (fun D _ r => r.1.1.elim 0 fun kept => if ∃ l ∈ r.1.2, D.Sound l.1 l.2.1 l.2.2 kept then ending H U ρ i φ kept r.2 else 0)
      (fun _ _ _ _ => rfl) (fun D j o => by rcases o with ⟨_ | kept, l⟩ <;> simp [ending])
      (fun D j kept y hy => ending_lost hφ0 hy kept)]
    · refine congrArg _ (funext fun y => ?_)
      rcases y with _ | y
      · rfl
      · have : (hybrid (F := F) ρ (s.withTrapdoor π) π i (some fun D => D.party) back).exact i = true := by simp [hybrid]
        rw [Option.elim_some, Option.elim_some, this, worth_scene_run, flows_logged, mean_map]; rfl
    · simp only [hybrid, Option.filter, hc, decide_false, Bool.false_eq_true, if_false, Option.getD_none] at hn
      obtain ⟨k', h⟩ := first_member D j x hn
      cases h; rfl
end Moulin.Engine
