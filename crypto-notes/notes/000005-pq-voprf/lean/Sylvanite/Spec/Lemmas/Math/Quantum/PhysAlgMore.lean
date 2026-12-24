import Sylvanite.Spec.Math.Quantum.PhysAlg
/-!
`onDb R A` (`A` on the first component, identity on the second) commutes with swap, control, oracle, read, measure and
compiled programs, some under hypotheses.
-/
open Matrix
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q Q₂ Y β : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)]
  {M : Reg Q} {D₂ : Finset Q₂} {A : Matrix M.W M.W ℂ}

theorem onDb_pos {v w : Bas R M} (h : v.2 = w.2) : onDb R A v w = A v.1 w.1 := if_pos h
theorem onDb_neg {v w : Bas R M} (h : v.2 ≠ w.2) : onDb R A v w = 0 := if_neg h

theorem onDb_mulVec (ψ : Vec (Bas R M)) : onDb R A *ᵥ ψ = onW A ψ := by
  funext b
  show ∑ w, onDb R A b w * ψ w = ∑ w, A b.1 w * ψ (w, b.2)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single b.2 (fun d _ h => by rw [onDb_neg h.symm, zero_mul]) (by simp),
    onDb_pos (v := b) (w := (w, b.2)) rfl]

theorem perform_commutes {γ : Type} [Fintype γ] {K : γ → Lin (Bas R M)} {h}
    (hK : ∀ j ψ, K j (onW A ψ) = onW A (K j ψ)) :
    (perform (M := M.withDb R D₂) (R₂ := R₂) (RY := RY) K h).Commutes (onDb R A) :=
  .op _ _ (fun _ => @toMatrix_comm _ _ (Classical.decEq _) _ _ fun ψ => by
    rw [onDb_mulVec, onDb_mulVec, hK]) fun _ => .pure _

namespace COp
variable {m : Mixed R M R₂ D₂}

theorem swap_commutes (h : m.Commutes A) (L) :
    ((COp.swap (β := β) L m).run (RY := RY)).Commutes (onDb R A) :=
  perform_commutes fun _ => swapAt_onW (h.q _) L

theorem ctrl_commutes (h : m.Commutes A) (L) :
    ((COp.ctrl (β := β) L m).run (RY := RY)).Commutes (onDb R A) :=
  perform_commutes fun _ => ctrl_onW (h.q _) L

theorem oracle_commutes (h : m.Commutes A) (L) :
    ((COp.oracle (β := β) L m).run (RY := RY)).Commutes (onDb R A) := by
  refine Prog.Commutes.askOp ⟨fun H v w => ?_, fun v w e => h.rgt _ _ fun e' => e ?_⟩
  · by_cases e : v.2 = w.2
    · refine (onDb_pos (v := (m.mid L).σ H v) (w := (m.mid L).σ H w) e).trans (Eq.trans ?_ (onDb_pos e).symm)
      show A ((m.q H).σ (view L v.2).total v.1) ((m.q H).σ (view L w.2).total w.1) = _
      rw [e]; exact (h.q H).1 _ _ _
    · exact (onDb_neg (v := (m.mid L).σ H v) (w := (m.mid L).σ H w) e).trans (onDb_neg e).symm
  · by_cases e₂ : v.2 = w.2
    · exact (onDb_pos e₂).trans e'
    · exact onDb_neg e₂

theorem read_commutes (x : M.D) :
    ((COp.read (β := β) (R₂ := R₂) (D₂ := D₂) x).run (RY := RY)).Commutes (onDb R A) :=
  perform_commutes fun
    | none, ψ => by
      simp only [readKraus, LinearMap.comp_apply, swap_onW]; exact proj_onW (fun d => d x = none) _
    | some r, ψ => by simp only [readKraus, LinearMap.comp_apply, swap_onW, take_onW]

theorem meas_commutes (g : Part R → β) (L) :
    ((COp.meas (R₂ := R₂) (M := M) (D₂ := D₂) g L).run (RY := RY)).Commutes (onDb R A) :=
  (perform_commutes fun i => proj_onW (fun d => g (view L d) = i.1)).map _

end COp

theorem Mixed.compile_commutes {m : Mixed R M R₂ D₂} (h : m.Commutes A) (L) :
    (m.compile (β := β) (RY := RY) L).run.Commutes (onDb R A) := by
  unfold Mixed.compile
  have k : ∀ o : COp β R R₂ M D₂, (o.run (RY := RY)).Commutes (onDb R A) →
      (cop (RY := RY) o).run.Commutes (onDb R A) := fun o h => by rwa [CProg.run_cop]
  have s := k _ (COp.swap_commutes h L)
  split_ifs <;> simp only [CProg.run_bind]
  · exact s.bind fun _ => (k _ (COp.ctrl_commutes h L)).bind fun _ => s
  · exact s.bind fun _ => (k _ (COp.oracle_commutes h L)).bind fun _ => s

theorem AP.compile_commutes (x : AP R) (L) :
    (x.compile (β := β) (R₂ := R₂) (M := M) (D₂ := D₂) (RY := RY) L).run.Commutes (onDb R A) := by
  cases x with
  | prog q r => exact .pure _
  | ask q =>
    cases h : L.get q with
    | some r => simp only [AP.compile, h]; exact .pure _
    | none =>
      simp only [AP.compile, h, CProg.run_map]
      refine Prog.Commutes.map ?_ _
      split_ifs
      · rw [CProg.run_cop]; exact COp.read_commutes _
      · exact .sample _ _ fun _ => .pure _

end Sylvanite.Quantum
