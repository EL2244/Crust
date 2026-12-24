import MoulinUnaided.Carries.Proof.Engine.RunShape
import MoulinUnaided.Carries.Proof.Shared.RunAlone
import MoulinUnaided.Proof.Shared.RunIso
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {i : ℕ}
  {S : Moulin.Engine.Task G → Crs G} {μ : Mode F} {φ : Payoff U α}
theorem ending_lostC {π own back D j} (hφ0 : ∀ f (w : World G) u, w.Sane ρ → (∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) → φ f w u = 0)
    {y : Paused U α} (hy : y.Fit ρ i S (hybridC ρ S π i own back) D j) (kept : Kept G) :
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
theorem isolates_coreC (ν : Naming G) (𝒜 : Adv F ν α) (event : α → U.σ → Prop) (hG : G.Ok) (hρ : ρ.Ok) (i : ℕ) (back : Bool)
    (s : Crs ν.N) (hs : s.Rings) :
    ∃ (σ : Type) (pre : PMF (Option (Scene G × Party G × σ))) (h : Network G σ) (g : Kept G → σ → ℝ≥0∞), (∀ a u, g a u ≤ 1) ∧
      (∀ y, some y ∈ pre.support → y.1.Ok y.2.1 ∧ ∃ π, y.1.s = ν.str (s.withTrapdoor π) y.1.t) ∧
      ∀ own, distM H (solveC ν ρ 𝒜 U event i back s own) true =
        mean pre (·.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g) := by
  let φ : Payoff U α := fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0
  let μ (π : Trapdoor ν.N) : Mode F := hybridC ρ (ν.str (s.withTrapdoor π)) (ν.keys π) i (some fun D => D.partyC) back
  refine ⟨Option (Paused U α), (distM H U.init).bind fun r => (plantLaw ν.N).bind fun π =>
    beforeC H U ρ i (ν.str (s.withTrapdoor π)) (μ π) (𝒜 r.1 (s.withTrapdoor π)) .empty r.2, hubAtC H U ρ i, endingC H U ρ i φ,
    ?_, fun y hy => ?_, fun own => ?_⟩
  · rintro a (_ | y)
    · exact zero_le
    · exact earns_le_oneC _ _ _ _ _ _ (fun _ _ _ => by simp only [φ]; split <;> simp) _ _ _
  · obtain ⟨r, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨π, hπ, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨t, ht, hh, hD⟩ := before_supportC hy
    rw [hD]
    exact ⟨⟨hG, ht, hρ t ht, hh, rfl, rings_str ν (rings_planted hs hπ) t⟩, π, rfl⟩
  · rw [solve_eqC, onPlantC, mean_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [mean_bind]
    refine congrArg _ (funext fun π => ?_)
    have hat : hybridC ρ (ν.str (s.withTrapdoor π)) (ν.keys π) i own back = (μ π).at i own := by
      simp only [hybridC, Mode.at, μ]
      congr 1
      funext c
      by_cases h : c = i <;> simp [h, Option.filter]
    have hφ0 f (w : World G) u (hw : w.Sane ρ) (h : ∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) : φ f w u = 0 :=
      if_neg fun hp => by obtain ⟨a, ha, hl, hk⟩ := hw.passed i hp.2; rw [h a ha hl] at hk; cases hk
    rw [hat, isolateC (hides_hybridC (ν.keys π) i _ back) (fun c hc D j x m k hn => ?_) hφ0 (fun _ _ _ _ _ => rfl)
      (fun D _ r => r.1.1.elim 0 fun kept => if ∃ l ∈ r.1.2, D.Sound l.1 l.2.1 l.2.2 kept then endingC H U ρ i φ kept r.2 else 0)
      (fun _ _ _ _ => rfl) (fun D j o => by rcases o with ⟨_ | kept, l⟩ <;> simp [endingC])
      (fun D j kept y hy => ending_lostC hφ0 hy kept)]
    · refine congrArg _ (funext fun y => ?_)
      rcases y with _ | y
      · rfl
      · have : (hybridC (F := F) ρ (ν.str (s.withTrapdoor π)) (ν.keys π) i (some fun D => D.partyC) back).exact i = true := by simp [hybridC]
        rw [Option.elim_some, Option.elim_some, this, worth_scene_run, flows_logged, mean_map]; rfl
    · simp only [hybridC, Option.filter, hc, decide_false, Bool.false_eq_true, if_false, Option.getD_none] at hn
      obtain ⟨k', h⟩ := first_memberC D j x hn
      cases h; rfl
theorem isolatesC : IsolatesC := fun _ _ _ ν _ _ 𝒜 _ event h => isolates_coreC ν 𝒜 event h.2.1 h.2.2.1
end MoulinUnaided.Engine.Shared
