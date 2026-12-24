import ExactSeeds.Robust.Witness.ProgressRate
import ExactSeeds.Robust.Witness.ProgressControlSmall
/-! # The robust form on points: a coordinator that changes its reports is caught

The coordinators here run as written and change only what they report. The law of their game is the image of the law of the written game, so
the rate of signing gives a lower bound on the chance of an unfair report. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine
open Further (Regular)

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
/-- A change of the output of the coordinator changes the first part of the ends and nothing else. -/
theorem law_altered {α β : Type} (H : Bytes → Out) (E : Rho → Mat) (cap : ℕ) (a : Rho × Mat) (s : Pair) (A : G.Cheaters ρ) (P : G.Chair ρ H E α)
    (φ : α → β) : (World.plain H E).env.law (G.onPoints ρ _ cap a s (beside H E A (φ <$> P))) =
      ((World.plain H E).env.law (G.onPoints ρ _ cap a s (beside H E A P))).map fun y => (φ y.1, y.2) := by
  rw [← Env.law_map]
  simp only [onPoints, beside, aside, serve_map, Functor.map_map, map_bind]
/-- The report with another fate and blame in place of a signature. -/
def altered (φ : Sig → Fate × G.Blame) (x : G.Report) : G.Report := match x.fate with
  | .signed σ => ⟨x.req, (φ σ).1, (φ σ).2⟩
  | _ => x
/-- The change gives another signature, hides the signature and blames nobody, or blames some holder. -/
def Alters (φ : Sig → Fate × G.Blame) : Prop := ∀ σ, (∃ σ' ≠ σ, (φ σ).1 = .signed σ') ∨ (φ σ).1 = .lost ∨ (φ σ).2.named ∪ (φ σ).2.late ≠ ∅

theorem altered_unfair {H a s next i} {φ : Sig → Fate × G.Blame} (h : Alters φ) (nobody : G.corrupt = ∅) {y : Ends ρ (List G.Report)}
    (k : SignsAt H a s next i y) : ∃ x ∈ (y.1.map (altered φ))[i]?, ¬ x.Fair H a s y.2.2.1 y.2.2.2 := by
  obtain ⟨⟨r, _, b⟩, at', σ, rfl, -, -, -, -, st⟩ := k
  refine ⟨⟨r, (φ σ).1, (φ σ).2⟩, by rw [List.getElem?_map, at']; rfl, fun ⟨clean, fair⟩ => ?_⟩
  have e : (φ σ).2.named ∪ (φ σ).2.late = ∅ := subset_empty.1 (nobody ▸ clean)
  rcases h σ with ⟨σ', ne, e'⟩ | e' | e'
  · dsimp only at fair st
    rw [e'] at fair
    obtain ⟨-, τ, st', -, -, same⟩ := fair
    exact ne ((same (nobody ▸ disjoint_empty_right _)).trans (Option.some.inj (Prog.ret.inj (st'.symm.trans st))))
  · dsimp only at fair
    rw [e', e] at fair
    exact fair (disjoint_empty_left _)
  · exact e' e

/-- Control with contrast, in the game on points. Take a valid profile at the design's slots with `f ≤ 12` and nobody faulty, a matrix with small
terms, a key with `s₁ = 0` and `s₂` in `[-4, 4]`, an admitted message and `2f + 1` or more online holders. Let the coordinator run as written, and then
report in place of each signature another signature, an attempt given up, or some blame. On an engine at the design's sizes, report `i` is then
unfair with chance at least 0.176. Under the written coordinator some report is unfair with chance below `2^-119`. Only the reports are
changed. Both figures follow from the claims, and no run is played by hand. -/
theorem altered_caught (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (ρ : Rule) (z : ρ.Z) (a : Rho × Mat) (s₂ : Vec 6 ℤ) (msg : Bytes)
    (runs i B : ℕ) (V : Γ.Valid) (slots : Γ.σ = design) (few : Γ.f ≤ 12) (admits : Γ.admits msg) (r : Regular B a.2) (short : size s₂ ≤ 4)
    (lt : i < runs) (many : runs ≤ 2 ^ 64) :
    ∃ G : Engine Γ, G.corrupt = ∅ ∧ G.Sized ∧ ∀ (O : Finset G.H) known key (φ : Sig → Fate × G.Blame), 2 * Γ.f + 1 ≤ #O → Alters φ →
      let next (l : List G.Report) : G.Job ρ := { striking z msg l with O := O }
      0.176 ≤ (((World.plain H E).env.law (G.onPoints ρ _ runs a (0, s₂) (beside H E (silent G ρ)
        (List.map (altered φ) <$> chair H E (a, image a.2 (0, s₂)) known key next runs)))).toOuterMeasure
          {y | ∃ x ∈ y.1[i]?, ¬ x.Fair H a (0, s₂) y.2.2.1 y.2.2.2}).toReal ∧
      unfair H E runs a (0, s₂) known key next runs (silent G ρ) < 1 / 2 ^ 119 := by
  obtain ⟨G, n, h, k, nobody, sized, small, all⟩ := needs_online_set H E Γ ρ z a (0, s₂) msg ∅ runs V slots few admits
    ⟨by simp [size], short⟩ (by simp) (by omega) many
  refine ⟨G, nobody, sized, fun O known key φ large alters => ?_⟩
  obtain ⟨cnt, ok, -⟩ := all O known key
  refine ⟨?_, (ok large).2⟩
  have x := signs_often H E Γ G ρ runs a (0, s₂) known key _ runs _ n h k (ok large).1 cnt 1 i B nobody lt slots r
    fun _ => (ExactSeeds.Witness.calm_no_first H a.2 _ short).ge
  have e : (0.176 : ℝ) ≤ 0.177 * 1 - 1 / 2 ^ 70 - 2 * (1 / 2 ^ 119) := by norm_num
  rw [law_altered, PMF.toOuterMeasure_map_apply]
  refine le_trans (by linarith) (x.trans (ENNReal.toReal_mono (event_ne_top _ _) (MeasureTheory.OuterMeasure.mono _ fun y hy => ?_)))
  exact altered_unfair alters nobody hy
/-- Witness: a change that turns each hint of the signature meets the premise of the control. -/
theorem alters_met (G : Engine Γ) : Alters (G := G) fun σ => (.signed { σ with h := fun k => !σ.h k }, ⟨∅, ∅⟩) := fun σ =>
  .inl ⟨_, fun e => by simpa using congrFun (congrArg Sig.h e) 0, rfl⟩
end ExactSeeds.Robust.Witness
