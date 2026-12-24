import Cost.Proof.LogicParts
import Cost.Proof.Sim
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 300
namespace Cost
open Classical Finset Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {c : Code} {n : ℕ}

theorem Ex.mapThrough {p : Prog Q R α} {f : α → β} {r : Rep α} {r' : Rep β} {c' : Code} {n' : ℕ} (h : Ex E δ J v p r c n)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) r' c' n') : Ex E δ J v (f <$> p) r' (.comp c' (.pair .id c)) (n + n' + 3) :=
  Ex.map (s := fun _ => r') (h := h) (h' := h')
end Cost
