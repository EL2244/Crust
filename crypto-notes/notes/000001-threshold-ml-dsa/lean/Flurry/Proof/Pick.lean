import Flurry.Proof.EndLast
import Flurry.Proof.Mirror
/-! # The step Guesses: the forged key holds a hidden piece, and its number is one of U -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Ending
open scoped ENNReal
variable {G : Setting}

theorem chance_le_sum {p : Prog (Bytes ⊕ Own G) (Plain G) Prop} {n : ℕ} {p' : ℕ → Prog (Bytes ⊕ Own G) (Plain G) Prop}
    (h : ∀ g, mean (Common.fixed g p) ind ≤ ∑ i ∈ range n, mean (Common.fixed g (p' i)) ind) :
    chance p ≤ ∑ i ∈ range n, chance (p' i) := by
  have sum : ∀ f : ℕ → ℝ≥0∞, (n + 1 : ℕ) * mean (unif (Fin (n + 1))) (fun i => if i.val < n then f i else 0) =
      ∑ i ∈ range n, f i := fun f => by
    rw [mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by simp) (by simp),
      Fin.sum_univ_eq_sum_range (fun i => if i < n then f i else 0), sum_range_succ, if_neg (lt_irrefl n), add_zero]
    exact sum_congr rfl fun i hi => if_pos (mem_range.1 hi)
  refine (chance_le (p' := sample (unif (Fin (n + 1))) >>= fun i => if i.val < n then p' i else pure False) (n + 1 : ℕ) 0
    fun g => (h g).trans_eq ?_).trans_eq ?_
  · rw [add_zero, ← sum, fx_bind, fx_sample, mean_bind]
    refine congrArg _ (mean_congr _ fun i _ => ?_)
    split_ifs
    · rfl
    · rw [fx_pure, mean_pure]; exact (if_neg id).symm
  · rw [add_zero, ← sum]
    refine congrArg _ ((PMF.bind_apply ..).trans (mean_congr _ fun i _ => ?_))
    show chance (if i.val < n then p' i else pure False) = _
    split_ifs
    · rfl
    · exact PMF.pure_apply_of_ne False True (by simp)

theorem ind_le_of {p : Prop} {x : ℝ≥0∞} (h : p → 1 ≤ x) : ind p ≤ x := by
  unfold ind; split
  · exact h ‹_›
  · exact zero_le
theorem worth_sum {Q α σ : Type} {R : Q → Type} (h : Kernel R σ) (n : ℕ) (fin : ℕ → α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    worth h (fun a s => ∑ i ∈ range n, fin i a s) p s = ∑ i ∈ range n, worth h (fin i) p s := mean_sum ..

theorem guesses (keeping : Keeping) : Guesses := by
  intro G E 𝒜 few hP hE
  obtain ⟨I, hI⟩ := keeping G few hP
  refine chance_le_sum fun g => ?_
  simp only [mean_game, mean_pure', ← mean_sum, ← worth_sum]
  refine mean_mono _ fun A _ => mean_mono _ fun rho _ => worth_kept (t := 0) hI aims_none (fun f s hs => ?_) _
  obtain ⟨K, c, -, e⟩ := fx_reading (g := g) (rho := rho) (A := A) (make := trueKey A) (won E) f s.2
  rw [ends, e, mean_pure]
  refine ind_le_of fun w => ?_
  obtain ⟨p, pl, lt, -⟩ := backed_key hs.2 (hI.inv _ hs.1) (hE _ _ _ w.2)
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_range.2 lt))
  have e' := congrArg (PMF.map fun r => (fun m K => r.1 m K ∧ (K.plant f.r.kid).map Prod.fst = some p.1, r.2)) e
  rw [PMF.pure_map, Mirror.reading_eq, fx_map, PMF.map_comp] at e'
  rw [ends, Mirror.reading_eq, fx_map]
  refine le_of_eq ((congrArg (mean · _) e').trans ((mean_pure _ _).trans (if_pos ⟨w, ?_⟩))).symm
  rw [c.mild.1.plant, pl]; rfl
end Flurry
