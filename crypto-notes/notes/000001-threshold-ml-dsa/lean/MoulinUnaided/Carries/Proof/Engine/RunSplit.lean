import Moulin.Proof.Engine.RunSplit
import MoulinUnaided.Carries.Proof.Engine.RunInv
import MoulinUnaided.Carries.Proof.Engine.RunInvGrow
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {π : Trapdoor G} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ} {takes : Task G → U.σ → Prop}

theorem gate_casesC {lay} (hU : IdealRules H U base coins takes lay) (w : World G) (c : ℕ) (a : Run G) (v : F.W) (u : U.σ) :
    lawU H U ((realC ρ s).pass w c a v) u = .pure (none, u) ∧ lawU H U (w.finalCall ρ s a v) u = .pure (none, u) ∨
      ∀ r ∈ (lawU H U ((realC ρ s).pass w c a v) u).support, r.1.isSome := by
  cases hk : a.kept with
  | none => exact .inl ⟨by simp only [realC, World.entry, hk]; rfl, by simp only [World.finalCall, hk]; rfl⟩
  | some kept =>
    cases ho : kept.out with
    | none => exact .inl ⟨by simp only [realC, World.entry, hk, Option.bind_eq_bind, Option.bind_some, ho]; rfl,
        by simp only [World.finalCall, hk, ho]; rfl⟩
    | some o =>
      obtain ⟨e, he, ht⟩ : ∃ e, w.entry ρ s a = some e ∧ e.t = a.dg.1 :=
        ⟨_, by simp only [World.entry, hk, Option.bind_eq_bind, Option.bind_some, ho]; rfl, rfl⟩
      have e0 : lawU H U ((realC ρ s).pass w c a v) u = distM H (U.enter v e u) := by
        simp only [realC, he]; exact lawU_enter H U v e u
      rw [e0]
      by_cases hf : takes e.t u
      · exact .inr ((hU.fits v e u).2 hf)
      · refine .inl ⟨(hU.fits v e u).1 hf, ?_⟩
        simp only [World.finalCall, hk, ho, lawU_inTop]
        exact hU.refuse _ _ _ _ _ (ht ▸ hf :)
theorem unpassed_leC {lay} (hU : IdealRules H U base coins takes lay) (event : α → U.σ → Prop) (i : ℕ) (own : Option (Code G)) (A : Att F α)
    (w : World G) (u : U.σ) :
    earnsC H U ρ s (hybridC ρ s π i own false) (fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0) A w u ≤
      earnsC H U ρ s (hybridC ρ s π i own true) (fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0) A w u := by
  refine earns_coupleC (Lost := fun w => i ∈ w.passed) (T := fun w u w' u' => w = w' ∧ u = u')
    (fun x w w' h hm => hm.grows.passed.subset h) (fun f w u h => if_neg fun h' => h'.2 h)
    (fun f w u w' u' h => by rw [h.1, h.2]) ?_ A ⟨rfl, rfl⟩
  rintro x w u _ _ ⟨rfl, rfl⟩ g g' hg h0
  have same (e : answerC ρ s (hybridC ρ s π i own false) x w = answerC ρ s (hybridC ρ s π i own true) x w) :
      mean (lawMoveC H U ρ s (hybridC ρ s π i own false) x w u) (fun r => g r.1.1 r.1.2 r.2) ≤
        mean (lawMoveC H U ρ s (hybridC ρ s π i own true) x w u) fun r => g' r.1.1 r.1.2 r.2 := by
    rw [lawMoveC, lawMoveC, e]; exact mean_mono _ fun r _ => hg _ _ _ _ _ ⟨rfl, rfl⟩
  cases x with
  | pass c v =>
    by_cases hc : c = i
    swap
    · exact same (by simp only [answerC, answer, hybridC, hc, false_and])
    subst hc
    cases ha : w.runs[c]? with
    | none => exact same (by simp only [answerC, answer, ha])
    | some a =>
      by_cases h1 : a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .final a.dg
      swap
      · exact same (by simp only [answerC, answer, ha, if_neg h1])
      have e0 : (hybridC (F := F) ρ s π c own false).pass w c a v = (realC ρ s).pass w c a v := by simp [hybridC]
      have e1 : (hybridC (F := F) ρ s π c own true).pass w c a v = w.finalCall ρ s a v := by simp [hybridC]
      simp only [lawMoveC, answerC, answer, ha, if_pos h1, lawU_map, mean_map, e0, e1]
      obtain ⟨h2, h3⟩ | h2 := gate_casesC (ρ := ρ) (s := s) hU w c a v u
      · rw [h2, h3, mean_pure, mean_pure]; exact hg _ _ _ _ _ ⟨rfl, rfl⟩
      · exact (mean_le _ fun r hr => (h0 _ _ _ (by simp [h2 r hr])).le).trans zero_le
  | _ => exact same rfl
theorem hybrid_succC (i : ℕ) :
    hybridC (F := F) ρ s π (i + 1) none false = hybridC ρ s π i (some fun D => D.partyC) true := by
  unfold hybridC
  congr 1
  · funext c; by_cases h : c = i <;> simp [h, Option.filter]
  · funext c; simp [le_iff_lt_or_eq]
  · funext w c a; simp [le_iff_lt_or_eq]
theorem splitsC : SplitsC := by
  rintro G F α H ρ 𝒜 U event ⟨-, -, base, coins, takes, hU, -⟩ i
  let μ (back : Bool) (s : Crs G) (π : Trapdoor G) : Mode F := hybridC ρ s π i (some fun D => D.partyC) back
  let T (back : Bool) (φ : Payoff U α) := mean (Shared.Circuit.Stock.lawH 0 crs) (onPlantC H U ρ 𝒜 (μ back) φ)
  let yes : Payoff U α := fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0
  let no : Payoff U α := fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0
  have fin (back : Bool) (φ : Payoff U α) (h : ∀ f w u, φ f w u ≤ 1) : T back φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun s => mean_le_one _ fun r => mean_le_one _ fun π => earns_le_oneC H U ρ _ _ φ h _ _ _)
  have hy (back : Bool) : T back yes ≠ ⊤ := fin back yes fun f w u => by simp only [yes]; split_ifs <;> simp
  have hn (back : Bool) : T back no ≠ ⊤ := fin back no fun f w u => by simp only [no]; split_ifs <;> simp
  have sum (back) : plantedC H ρ 𝒜 U event (μ back) = (T back yes).toReal + (T back no).toReal := by
    have e : (fun f _ u => if event f u then 1 else 0 : Payoff U α) = fun f w u => yes f w u + no f w u := by
      funext f w u; by_cases h : event f u <;> by_cases h' : i ∈ w.passed <;> simp [yes, no, h, h']
    rw [planted_eqC, ← ENNReal.toReal_add (hy back) (hn back), e]
    refine congrArg _ (Eq.trans (congrArg _ (funext fun s => ?_)) (mean_add _ (onPlantC H U ρ 𝒜 (μ back) yes) (onPlantC H U ρ 𝒜 (μ back) no)))
    simp only [onPlantC, earns_addC, mean_add]
  have w (back) : wonC H ρ 𝒜 U event i back (fun D => D.partyC) = (T back yes).toReal := won_eqC H U ρ 𝒜 event i back _
  have g0 : gameAtC H ρ 𝒜 U event i (some fun D => D.partyC) false =
      (T false yes).toReal + (T false no).toReal := sum false
  have g1 : gameAtC H ρ 𝒜 U event (i + 1) none false = (T true yes).toReal + (T true no).toReal := by
    rw [gameAtC, funext₂ fun s π => hybrid_succC (ρ := ρ) (s := s) (π := π) i]; exact sum true
  have le : (T false no).toReal ≤ (T true no).toReal := ENNReal.toReal_mono (hn true)
    (mean_mono _ fun s _ => mean_mono _ fun r _ => mean_mono _ fun π _ => unpassed_leC hU event i _ _ _ _)
  rw [g0, g1, w, w]
  exact ⟨by linarith, le_add_of_nonneg_right ENNReal.toReal_nonneg⟩
end Moulin.Engine
