import LowerBounds.Trapdoor.Inside.Proof.Swap
import LowerBounds.Trapdoor.Fold.Main
/-! # The claim with a tag

With the table in the view, the second attacker is the honest attacker of a merge whose inner prover calls nothing. -/
noncomputable section
namespace LowerBounds.Trapdoor.Inside
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {u : ℕ}

section Merges
variable {S : Merge Γ u} {j : Fin u} (F : Phase S) (E : Extractor S j)
/-- Step A for a folded merge, from the three facts that it uses. -/
theorem miss_le {a δ' φ : ℝ} (ha : a ≤ S.accept (F.lift F.fold.honest))
    (hx : S.accept (F.lift F.fold.honest) - δ' ≤ E.extract (F.lift F.fold.honest))
    (hs : Γ.suf Env.closed (F.extractor E).forger ≤ φ) : (F.extractor E).missWithState ≤ 1 - a + δ' + φ := by
  have c := toReal_le_add (F.extractor E).honest_le (PMF.coe_le_one _ _) (sufE_le_one _)
  rw [← Extractor.extract_eq, ← suf_eq, toReal_false, (fold S F _).2 j E] at c
  simp only [Extractor.missWithState]; linarith
/-- If the phase is one draw, the folded extractor's set-up is the set-up and that draw. -/
theorem ex_first {μ : PMF F.T} (h : ∀ pp pks, F.run pp pks = sample μ) (k : Fin u → Γ.PK × Γ.SK)
    (G : ((S.PP × F.T) × E.St) × Log Γ → ℝ≥0∞) :
    ex ((F.extractor E).first k) G = ex (E.first k) fun r => ex μ fun g => G (((r.1.1, g), r.1.2), r.2) := by
  have e : (F.extractor E).first k = runs (k j).2 ((E.start (pub k) (others k j)).bind fun a =>
      ((F.run a.1 (pub k)).serve E.answer a.2).bind fun b => .ret ((a.1, b.1), b.2)) [] := rfl
  refine (congrArg (ex · G) (e.trans (runs_bind ..))).trans ((ex_bind _ _ _).trans ?_)
  refine congrArg (ex _) (funext fun r => ?_)
  rw [h]
  refine (congrArg (ex · G) (runs_draw (k j).2 μ (fun g => .ret ((r.1.1, g), r.1.2)) r.2)).trans ?_
  simp only [ex_bind, runs_ret, ex_pure]
theorem view_eq {μ : PMF F.T} (h : ∀ pp pks, F.run pp pks = sample μ) :
    (F.extractor E).view = E.view.bind fun w => μ.map fun g => (w.1, w.2, g) := by
  ext w
  rw [apply_eq_ex, apply_eq_ex, ex_bind, Extractor.ex_view, Extractor.ex_view]
  refine congrArg (ex _) (funext fun k => (ex_first F E h k _).trans ?_)
  simp only [ex_map]
/-- Part (i), from the misses of the decoders with a state. -/
theorem hides_of_miss (S : Merge Γ u) [Fintype S.Y] [Nonempty S.Y] (E : (j : Fin u) → Extractor S j) {γ ε κ β ζ : ℝ}
    (hm : ∀ j, (E j).missWithState ≤ γ) (hH : Hides E ε) (hK : KeysSpread S κ β) (hκ : 0 ≤ κ) (hζ : 0 < ζ)
    (hsum : γ + ε ≤ ζ) : u * minBits κ β ζ ≤ Real.logb 2 (Fintype.card S.Y) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simpa using Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos (α := S.Y))
  let j₀ : Fin u := ⟨0, hu⟩
  refine count_claim S (E j₀).view (fun j => (E j).guess) κ β ζ hκ hζ (short_le hK (view_keys _)) fun j => ?_
  have a := (abs_apply_sub_le ((E j₀).view.bind (S.missTest j (E j).guess)) ((E j).view.bind (S.missTest j (E j).guess))
    true).trans ((statDist_bind_left _ _ _).trans (hH j₀ j))
  have b := miss_guess (E j)
  have c := hm j
  have d := (abs_le.1 a).2
  simp only [Merge.miss] at b ⊢; linarith
end Merges

open Asking
theorem tagged_claim : TaggedClaim := by
  intro Γ u X B _ _ _ S iY nY tag E δ εv δ' φ ε κ β ζ P ht hH hK hκ hζ hsum
  have a := toReal_le_add ((split (S.tagged tag)).trans (add_le_add (tagging_le P.lists tag ht) le_rfl))
    (S.games.acceptE_le_one _) (S.honestE_le_one _ _)
  rw [← honest_eq, ← honest_eq, ← Merge.accept_eq] at a
  have c := P.complete
  have l := P.looks
  refine @hides_of_miss Γ u (S.tagging tag).fold iY nY (fun j => (S.tagging tag).extractor (E j)) (δ + εv + δ' + φ) ε κ β ζ
    (fun j => ?_) (fun j j' => ?_) hK hκ hζ (by linarith)
  · refine (miss_le (S.tagging tag) (E j) (a := 1 - δ - εv) ?_ (P.extracts j) (P.strong j)).trans (by linarith)
    change _ ≤ S.games.accept (attacker (S.tagging tag)); linarith
  · rw [view_eq (S.tagging tag) (E j) (μ := unif (X → B)) fun _ _ => rfl,
      view_eq (S.tagging tag) (E j') (μ := unif (X → B)) fun _ _ => rfl]
    exact (statDist_bind_left _ _ _).trans (hH j j')

end LowerBounds.Trapdoor.Inside
