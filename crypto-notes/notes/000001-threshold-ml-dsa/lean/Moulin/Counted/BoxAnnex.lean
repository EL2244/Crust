import Cost.Proof.BoxDraw
import Cost.Proof.LogicParts
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 300
namespace Cost
open Classical Finset Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {c : Code} {n : ℕ}

theorem body_sum : ∀ {k : ℕ} (f : Fin k → Fin 256), body (List.ofFn f) = ∑ i, (f i).val * 256 ^ i.val
  | 0, _ => by simp [body]
  | k + 1, f => by
    rw [List.ofFn_succ, body_cons, body_sum, Fin.sum_univ_succ, mul_sum]
    simp [pow_succ, mul_comm, mul_left_comm]
theorem Ex.mapThrough' {p : Prog Q R α} {f : α → β} {r : Rep α} {r' : Rep β} {c' : Code} {n' : ℕ} (h : Ex E δ J v p r c n)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) r' c' n') : Ex E δ J v (f <$> p) r' (.comp c' (.pair .id c)) (n + n' + 3) :=
  Ex.map (s := fun _ => r') (h := h) (h' := h')
variable [Flips E]
omit [Flips E] in
theorem mute_fold {Q γ : Type} {R : Q → Type} {g : γ → ℕ → Prog Q R γ} (h : ∀ x w, Mute (g x w)) : ∀ (l : List ℕ) (x : γ), Mute (l.foldlM g x)
  | [], _ => trivial | w :: l, x => Mute.bind (mute_fold h l) (h x w)
end Cost
