import Sylvanite.Proof.Math.Quantum.VeilDefs
/-! Sums over the calls of a run as probabilities of programs that stop at a random call. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum

theorem tot_eq_stop {B X σ α : Type} [Fintype B] {RX : X → Type} (h : ∀ x, σ → KProg B (RX x × σ))
    {w : X → ℕ} {e : X → σ → Vec B → ℝ≥0∞} (he : ∀ x s ψ, w x = 0 → e x s ψ = 0)
    {c : Comp X RX α} {n : ℕ} (hc : c.Cost w n) (s ψ) :
    tot h e c s ψ = ∑ i : Fin n,
      wp ((stopAt w c i).sim h s) (fun o φ => o.1.elim 0 fun x => e x o.2 φ) ψ := by
  rw [Fin.sum_univ_eq_sum_range fun i =>
    wp ((stopAt w c i).sim h s) (fun o φ => o.1.elim 0 fun x => e x o.2 φ) ψ]
  induction c generalizing n s ψ with
  | pure a => simp [tot, stopAt]
  | sample p k ih =>
    simp only [tot, stopAt, Comp.sim, wp, ih _ (cost_of_sample hc _), Finset.mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  | query x k ih =>
    have hk := hc.of_query
    have sum : ∀ {m} (F : ℕ → RX x × σ → Vec B → ℝ≥0∞), ∑ i ∈ Finset.range m, wp (h x s) (F i) ψ =
        wp (h x s) (fun o φ => ∑ i ∈ Finset.range m, F i o φ) ψ := fun F => by
      simp only [Finset.sum_range, wp_sum]
    by_cases hw : w x = 0
    · have : ∀ i, stopAt w (.query x k) i = .query x fun r => stopAt w (k r) i := fun i => by
        cases i <;> simp [stopAt, hw]
      simp only [tot, this, he x s ψ hw, zero_add, wp_sim_query, sum]
      exact congrArg (wp _ · ψ) (funext₂ fun o φ => ih _ ((hk.2 _).mono (m := n) (by omega)) _ _)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ', add_comm]
      simp only [tot, stopAt, hw, if_false, wp_sim_query, sum]
      congr 1
      exact congrArg (wp _ · ψ) (funext₂ fun o φ => ih _ ((hk.2 _).mono (m := m) (by omega)) _ _)

theorem mul_ex_fin (n : ℕ) [NeZero n] (f : Fin n → ℝ≥0∞) :
    n * Ex (PMF.uniformOfFintype (Fin n)) f = ∑ i, f i := by
  simp only [Ex, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simpa using NeZero.ne n) (by simp), one_mul]

/-- A weighted sum over the outcomes of a measurement of `g`. -/
theorem sum_test_proj {B ι : Type} [Fintype B] (s : Finset ι) (g : B → ι) (hs : ∀ b, g b ∈ s)
    (t : ι → Prop) [DecidablePred t] (φ : Vec B) :
    ∑ i ∈ s, (if t i then 1 else 0) * nsq (proj (fun b => g b = i) φ) =
      nsq (proj (fun b => t (g b)) φ) := by
  classical
  simp only [nsq_proj, wsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single_of_mem (g b) (hs b) fun i _ hi => by simp [hi.symm]]
  simp

variable {Q : Type} {R : Q → Type} {M : Reg Q} {Lab A K J B : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem onW_basis (j : Fin (Fintype.card M.W)) (φ : Vec (Bas R M)) :
    onW ((Instr.readOut M.W).K j) φ = proj (fun b => Fintype.equivFin M.W b.1 = j) φ := by
  funext b
  by_cases h : Fintype.equivFin M.W b.1 = j <;>
    simp [onW, Instr.readOut, Matrix.diagonal_apply, proj, h]

variable [DecidableEq Lab] [Fintype A]
  [Nonempty A] (I : Veil R M Lab A K J B) {α : Type} {c : VeilGame R M Lab A K J B α}
namespace Veil

theorem wp_idealK (c : VeilGame R M Lab A K J B α) (T L) (f) (ψ : Vec (Bas R M)) :
    wp (c.sim idealK (T, L)) f ψ =
      wp ((c.sim ideal T).sim co L) (fun o => f (o.1.1, o.1.2, o.2)) ψ := by
  induction c generalizing T L ψ with
  | pure a => rfl
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b T L ψ)
  | query x k ih => simp only [Comp.sim_query, Comp.sim_bind, wp_bind, idealK, wp_map, ih]

theorem nsq_proj_false {B : Type} [Fintype B] {p : B → Prop} (h : ∀ b, ¬ p b) (φ : Vec B) :
    nsq (proj p φ) = 0 := by simp [nsq_proj, wsq, h]

theorem meets_zero (x : VeilX R M Lab A K J B) (T w) (h : wA x = 0) : ¬ I.Meets T x w := by
  rcases x with ((_ | _) | _) | (_ | _ | _ | _) <;> simp_all [wA, Meets]

theorem knows_zero (x : VeilX R M Lab A K J B) (T v) (h : wC x = 0) : ¬ I.Knows T x v := by
  rcases x with ((_ | _) | _) | (_ | _ | _ | _) <;> simp_all [wC, Knows]

end Veil
end Sylvanite.Quantum
