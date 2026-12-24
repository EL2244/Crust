import Whiteout.Statement.Hints
import Whiteout.Hints.Ledger
/-! # Adaptive hints from one copy -/

noncomputable section
namespace AdaptiveHints
open MeasureTheory ProbabilityTheory Matrix Classical
variable {ι κ X : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [MeasurableSpace X]

def Move.old (m : Move ι κ X) : Proof.Move ι κ X :=
  ⟨m.C, m.Γ, m.hC, m.hΓ, m.out, m.refuse, m.markov_out, m.markov_refuse⟩

theorem real_eq (m : Move ι κ X) (B : Matrix ι ι ℝ) (s : Vector ι) : ⇑((m.old.step B).real s) = m.real B s := by
  funext h
  unfold Move.real
  split_ifs with hok
  · exact m.old.real_ok hok s
  · exact m.old.real_refused hok s

theorem sim_eq (m : Move ι κ X) (B P₀ : Matrix ι ι ℝ) :
    ⇑((m.old.step B).sim (Proof.remaining P₀) (Proof.measM_remaining P₀)) = m.sim B P₀ := by
  funext ⟨h, V⟩
  have e : ((m.old.step B).sim (Proof.remaining P₀) (Proof.measM_remaining P₀)) (h, V) =
      (Proof.Br (Proof.remaining P₀ h) ((m.old.step B).C h) ((m.old.step B).Γ h) V).bind fun u =>
        (m.old.update B (h, u)).map fun h' => (h', V - Proof.aMap ((m.old.step B).C h) ((m.old.step B).Γ h) u) := by
    rw [Proof.Step.sim, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      ← Measure.deterministic_comp_eq_map measurable_prodMk_left, Measure.comp_assoc]
    refine congrArg _ (funext fun u => ?_)
    rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, Kernel.prod_apply, Kernel.deterministic_apply,
      Measure.prod_dirac]
    rfl
  rw [e]
  unfold Move.sim
  split_ifs with hok
  · have hok' : m.old.Ok B h := hok
    simp only [Proof.Move.step, if_pos hok', m.old.update_ok hok']
    rfl
  · have hok' : ¬ m.old.Ok B h := hok
    simp only [Proof.Move.step, if_neg hok', m.old.update_refused hok', Proof.aMap, transpose_zero, Matrix.zero_mul]
    have z (u : Vector κ) : V - Proof.mv (0 : Matrix ι κ ℝ) u = V := by
      ext i; simp
    simp only [z]
    rw [Measure.bind_const, measure_univ, one_smul]
    rfl

theorem fromOneCopy : FromOneCopy := fun ι κ X _ _ _ _ _ m B P₀ ν _ s n hB hgap => by
  have hP₀ : P₀.PosDef := by
    have : P₀ = (P₀ - B) + B := by abel
    rw [this]; exact hgap.add_posSemidef hB
  have e : (ν.prod (Proof.N s P₀⁻¹)).map (fun p : X × Vector ι => (((p.1, 0) : State ι X), Proof.mv P₀ p.2)) =
      (Proof.init ι ν).prod (Proof.N (Proof.mv P₀ s) P₀) := by
    rw [Proof.init, ← Proof.one_hint hP₀, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  have h := congrArg Measure.fst (Proof.hint_machine (fun n => (m n).old) hB hgap s ν n)
  rw [Measure.fst_compProd, ← e, Proof.simRun_comp] at h
  have h1 (μ) : ∀ n, Proof.simLaw (fun n => (m n).old.step B) (fun _ => Proof.remaining P₀)
      (fun _ => Proof.measM_remaining P₀) μ n = chain (fun n => (m n).sim B P₀) μ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Proof.simLaw, ih, chain, ← sim_eq]
  have h2 (μ) : ∀ n, Proof.realLaw (fun n => (m n).old.step B) s μ n =
      chain (fun n => (m n).real B s) μ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Proof.realLaw, ih, chain, ← real_eq]
  rw [h1, Proof.realRun, h2] at h
  exact h

end AdaptiveHints
end
