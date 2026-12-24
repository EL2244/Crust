import Ml87.Glaze.Moulin.Proof.Engine.RunSplit
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunBase
-- A copy of `MoulinUnaided.Proof.Shared.RunSplit`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G}
  {π : Moulin.Engine.Task G → Trapdoor G} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ} {takes : Moulin.Engine.Task G → U.σ → Prop}

theorem unpassed_le {lay} (hU : IdealRules H U base coins takes lay) (event : α → U.σ → Prop) (i : ℕ) (own : Option (Code G)) (A : Att F α)
    (w : World G) (u : U.σ) :
    earns H U ρ S (hybrid ρ S π i own false) (fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0) A w u ≤
      earns H U ρ S (hybrid ρ S π i own true) (fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0) A w u := by
  refine earns_couple (Lost := fun w => i ∈ w.passed) (T := fun w u w' u' => w = w' ∧ u = u')
    (fun x w w' h hm => hm.grows.passed.subset h) (fun f w u h => if_neg fun h' => h'.2 h)
    (fun f w u w' u' h => by rw [h.1, h.2]) ?_ A ⟨rfl, rfl⟩
  rintro x w u _ _ ⟨rfl, rfl⟩ g g' hg h0
  have same (e : answer ρ S (hybrid ρ S π i own false) x w = answer ρ S (hybrid ρ S π i own true) x w) :
      mean (lawMove H U ρ S (hybrid ρ S π i own false) x w u) (fun r => g r.1.1 r.1.2 r.2) ≤
        mean (lawMove H U ρ S (hybrid ρ S π i own true) x w u) fun r => g' r.1.1 r.1.2 r.2 := by
    rw [lawMove, lawMove, e]; exact mean_mono _ fun r _ => hg _ _ _ _ _ ⟨rfl, rfl⟩
  cases x with
  | pass c v =>
    by_cases hc : c = i
    swap
    · have e (a : Run G) : (hybrid (F := F) ρ S π i own false).pass w c a v = (hybrid ρ S π i own true).pass w c a v := by
        simp only [hybrid, hc, false_and]
      refine same ?_
      rw [answer_gate, answer_gate]
      simp only [Moulin.Engine.answer, e]
    subst hc
    cases ha : w.runs[c]? with
    | none => exact same (by rw [answer_gate, answer_gate]; simp only [Moulin.Engine.answer, ha])
    | some a =>
      by_cases h1 : a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .final a.dg
      swap
      · exact same (by rw [answer_gate, answer_gate]; simp only [Moulin.Engine.answer, ha, if_neg h1])
      have e0 : (hybrid (F := F) ρ S π c own false).pass w c a v = (Moulin.Engine.real ρ (S a.dg.1)).pass w c a v := by
        simp [hybrid, real_eq ρ (S a.dg.1)]
      have e1 : (hybrid (F := F) ρ S π c own true).pass w c a v = w.finalCall ρ (S a.dg.1) a v := by simp [hybrid]
      rw [lawMove, lawMove, answer_gate, answer_gate]
      simp only [Moulin.Engine.answer, ha, if_pos h1, lawU_map, mean_map, e0, e1]
      obtain ⟨h2, h3⟩ | h2 := gate_cases (ρ := ρ) (s := S a.dg.1) hU w c a v u
      · rw [h2, h3, mean_pure, mean_pure]; exact hg _ _ _ _ _ ⟨rfl, rfl⟩
      · exact (mean_le _ fun r hr => (h0 _ _ _ (by simp [h2 r hr])).le).trans zero_le
  | coin => exact same (answer_congr ρ S _ rfl)
  | _ => exact same rfl
theorem hybrid_succ (i : ℕ) :
    hybrid (F := F) ρ S π (i + 1) none false = hybrid ρ S π i (some fun D => D.party) true := by
  unfold hybrid
  congr 1
  · funext c; by_cases h : c = i <;> simp [h, Option.filter]
  · funext c; simp [le_iff_lt_or_eq]
  · funext w c a; simp [le_iff_lt_or_eq]
theorem splits_core (ν : Naming G) (𝒜 : Adv F ν α) (event : α → U.σ → Prop) (i : ℕ)
    (hle : ∀ (S : Moulin.Engine.Task G → Crs G) π (A : Att F α) u,
      earns H U ρ S (hybrid ρ S π i (some fun D => D.party) false)
        (fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0) A .empty u ≤
      earns H U ρ S (hybrid ρ S π i (some fun D => D.party) true)
        (fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0) A .empty u) :
    gameAt ν H ρ 𝒜 U event i (some fun D => D.party) false - won ν H ρ 𝒜 U event i false (fun D => D.party) ≤
      gameAt ν H ρ 𝒜 U event (i + 1) none false - won ν H ρ 𝒜 U event i true (fun D => D.party) ∧
    won ν H ρ 𝒜 U event i true (fun D => D.party) ≤ gameAt ν H ρ 𝒜 U event (i + 1) none false := by
  let μ (back : Bool) (s : Crs ν.N) (π : Trapdoor ν.N) : Mode F := hybrid ρ (ν.str s) (ν.keys π) i (some fun D => D.party) back
  let T (back : Bool) (φ : Payoff U α) := mean (Shared.Circuit.Stock.lawH 0 crs) (onPlant ν H U ρ 𝒜 (μ back) φ)
  let yes : Payoff U α := fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0
  let no : Payoff U α := fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0
  have fin (back : Bool) (φ : Payoff U α) (h : ∀ f w u, φ f w u ≤ 1) : T back φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun s => mean_le_one _ fun r => mean_le_one _ fun π => earns_le_one H U ρ _ _ φ h _ _ _)
  have hy (back : Bool) : T back yes ≠ ⊤ := fin back yes fun f w u => by simp only [yes]; split_ifs <;> simp
  have hn (back : Bool) : T back no ≠ ⊤ := fin back no fun f w u => by simp only [no]; split_ifs <;> simp
  have sum (back) : planted ν H ρ 𝒜 U event (μ back) = (T back yes).toReal + (T back no).toReal := by
    have e : (fun f _ u => if event f u then 1 else 0 : Payoff U α) = fun f w u => yes f w u + no f w u := by
      funext f w u; by_cases h : event f u <;> by_cases h' : i ∈ w.passed <;> simp [yes, no, h, h']
    rw [planted_eq, ← ENNReal.toReal_add (hy back) (hn back), e]
    refine congrArg _ (Eq.trans (congrArg _ (funext fun s => ?_)) (mean_add _ (onPlant ν H U ρ 𝒜 (μ back) yes) (onPlant ν H U ρ 𝒜 (μ back) no)))
    simp only [onPlant, earns_add, mean_add]
  have w (back) : won ν H ρ 𝒜 U event i back (fun D => D.party) = (T back yes).toReal := won_eq ν H U ρ 𝒜 event i back _
  have g0 : gameAt ν H ρ 𝒜 U event i (some fun D => D.party) false =
      (T false yes).toReal + (T false no).toReal := sum false
  have g1 : gameAt ν H ρ 𝒜 U event (i + 1) none false = (T true yes).toReal + (T true no).toReal := by
    rw [gameAt, funext₂ fun s π => hybrid_succ (ρ := ρ) (S := ν.str s) (π := ν.keys π) i]; exact sum true
  have le : (T false no).toReal ≤ (T true no).toReal := ENNReal.toReal_mono (hn true)
    (mean_mono _ fun s _ => mean_mono _ fun r _ => mean_mono _ fun π _ => hle _ _ _ _)
  rw [g0, g1, w, w]
  exact ⟨by linarith, le_add_of_nonneg_right ENNReal.toReal_nonneg⟩
theorem splits : Splits := by
  rintro G F α ν H ρ 𝒜 U event ⟨-, -, -, base, coins, takes, hU, -⟩ i
  exact splits_core ν 𝒜 event i fun _ _ A u => unpassed_le hU event i _ A _ u
end MoulinUnaided.Engine.Shared
