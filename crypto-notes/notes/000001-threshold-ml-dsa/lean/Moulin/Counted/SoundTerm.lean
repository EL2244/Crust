import Cost.Proof.BytesFn
import Cost.Proof.Sound
import Quantum.Proof.BaseServe
noncomputable section
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace Cost
open Classical Common Cost.Val Quantum Function MeasureTheory
open Cost.Data (code)
open scoped ENNReal
variable {Q α β γ σ : Type} {R : Q → Type} [∀ x, Data (R x)] {ρ : ℕ} {ε ε' η : ℝ≥0∞} {e : ℝ}

theorem Close.mono' {p p' : Prog Q R α} (h : Close ρ ε p p') (e : ε ≤ ε') : Close ρ ε' p p' :=
  fun σ g s hρ φ hφ => (h σ g s hρ φ hφ).trans (add_le_add_right e _)
theorem Close.trans' {p p' p'' : Prog Q R α} (h : Close ρ ε p p') (h' : Close ρ ε' p' p'') : Close ρ (ε' + ε) p p'' :=
  fun σ g s hρ φ hφ => (h σ g s hρ φ hφ).trans (by rw [← add_assoc]; exact add_le_add_left (h' σ g s hρ φ hφ) _)
theorem Close.of_same' {p p' : Prog Q R α} (h : Same p p') : Close ρ ε p p' := fun σ g s _ φ _ => by
  rw [h σ g s]; exact le_self_add
theorem Close.bind' {p p' : Prog Q R α} (h : Close ρ ε p p') (k : α → Prog Q R β) : Close ρ ε (p >>= k) (p' >>= k) :=
  fun σ g s hρ φ hφ => by
    rw [bind_eq, bind_eq, lawWith_bind, lawWith_bind, avg_bind', avg_bind']
    exact h σ g s hρ _ fun _ => avg_le_one _ hφ
theorem toReal_near' {a b : ℝ≥0∞} (hb : b ≤ 1) (h : a ≤ b + ε) (he : ε ≤ .ofReal e) (h0 : 0 ≤ e) :
    a.toReal ≤ b.toReal + e := by
  have fb : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  rw [← ENNReal.toReal_ofReal h0, ← ENNReal.toReal_add fb ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fb, ENNReal.ofReal_ne_top⟩) (h.trans (add_le_add_right he _))
theorem abs_near' {a b a' b' : ℝ} (h1 : a ≤ a' + e) (h2 : a' ≤ a + e) (h3 : b ≤ b' + e) (h4 : b' ≤ b + e) :
    |a - b| ≤ |a' - b'| + 2 * e := by
  rcases abs_cases (a' - b') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, abs_le] <;> constructor <;> linarith

def hashHost' (x : Bytes) (T : Bytes → Option Out) : PMF (Out × (Bytes → Option Out)) :=
  (T x).elim ((unif Out).map fun o => (o, update T x (some o))) fun o => .pure (o, T)
theorem law_eq' (p : P α) (T) : law p T = (lawWith hashHost' p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => simp [law, lawWith, PMF.pure_map]
  | draw l k ih => simp only [law, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    rw [law, lawWith, hashHost']
    cases T x <;> simp only [Option.elim, PMF.map_bind, PMF.bind_map, PMF.pure_bind, ih] <;> rfl
def pr' (p : P Prop) : ℝ≥0∞ := law p (fun _ => none) True
theorem pr_le' (p : P Prop) : pr' p ≤ 1 := PMF.coe_le_one _ _
theorem pr_eq' (p : P Prop) : pr' p = avg (lawWith hashHost' p fun _ => none) fun r => if r.1 = True then 1 else 0 := by
  rw [pr', law_eq', PMF.map_apply, avg]
  exact tsum_congr fun r => by by_cases h : r.1 <;> simp [h]
theorem Close.pr' {p p' : P Prop} (h : Close ρ ε p p') (hρ : 2050 ≤ ρ) : _root_.Cost.pr' p ≤ _root_.Cost.pr' p' + ε := by
  rw [pr_eq', pr_eq']
  exact h _ _ _ (fun _ _ r _ => (Small.out (α := Out) r.1).trans hρ) _ fun r => by split_ifs <;> simp
theorem Close.Pr' {p p' : P Prop} (h : Close ρ ε p p') (hρ : 2050 ≤ ρ) (he : ε ≤ .ofReal e) (h0 : 0 ≤ e) :
    Pr p ≤ Pr p' + e := toReal_near' (pr_le' _) (h.pr' hρ) he h0

end Cost
