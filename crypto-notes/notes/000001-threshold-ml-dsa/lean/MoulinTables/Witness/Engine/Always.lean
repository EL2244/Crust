import MoulinTables.Statement.Engine.Opened
import Common.Tools.Law

/-! # A chance that no host changes -/
noncomputable section
namespace MoulinTables.Opened.Witness
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open scoped ENNReal
variable {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {A : Prog Q R Prop} {y : ℝ≥0∞}

/-- The program returns a true proposition with the chance `y` beside each host. -/
def Always (A : Prog Q R Prop) (y : ℝ≥0∞) : Prop := ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s, mean (lawWith h A s) (fun r => ind r.1) = y
namespace Always
theorem via (a : Always A y) (k : (x : Q) → Prog Q' R' (R x)) : Always (A.via k) y := fun _ _ _ => by rw [lawWith_via]; exact a ..
theorem serve (a : Always A y) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Always (Prod.fst <$> A.serve k s) y := fun _ _ _ => by
  rw [mean_lawWith_map, mean_lawWith_serve]; exact a ..
theorem sample (μ : PMF β) {f : β → Prog Q R Prop} (a : ∀ b, Always (f b) y) : Always (sample μ >>= f) y := fun _ _ _ => by
  rw [mean_lawWith_sample_seq]; exact (congrArg _ (funext fun b => a b ..)).trans (mean_const ..)
theorem pr (a : Always A y) (W : Env Q R) : W.Pr A = y.toReal := by
  rw [Env.pr_eq_mean]; exact congrArg _ ((congrArg _ (funext fun s => a ..)).trans (mean_const ..))
/-- On both set-ups, the chance is the same. -/
theorem chance {G : Setting} [G.Chosen] (V : Build G) (X : G.Profile) {A : V.Game Prop} (a : Always A y) : V.chance X A = y.toReal := by
  have one (f) : V.O.real (above V.T X V.I f (A.at f)) = y.toReal := by
    have b : Always (above V.T X V.I f (A.at f)) y := ((((a.via _).serve _ _).serve _ _).serve _ _)
    obtain ⟨Y, S, P, T, I, z, _ | _⟩ := V
    · exact (sample _ fun _ => (b.via _).serve _ _).pr _
    · exact (b.serve _ _).pr _
  simp only [Build.chance, overF, one, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)
end Always

end MoulinTables.Opened.Witness
