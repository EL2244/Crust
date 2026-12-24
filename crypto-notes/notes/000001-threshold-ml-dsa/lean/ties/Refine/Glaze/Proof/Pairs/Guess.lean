import Refine.Glaze.Proof.Pairs.Names
/-! # Guesses of uniform keys -/
noncomputable section
namespace Refine.Glaze.Play.Names
open Classical Function Common
open scoped ENNReal
variable {κ β ι : Type} [Fintype κ] [Nonempty κ] [Fintype β] [Nonempty β]

theorem redraw (e : κ × β ≃ κ × β) (F : κ → ℝ≥0∞) : avg (unif κ) (fun a => avg (unif β) fun b => F (e (a, b)).1) = avg (unif κ) F := by
  have two (G : κ × β → ℝ≥0∞) : avg (unif κ) (fun a => avg (unif β) fun b => G (a, b)) =
      ∑' p : κ × β, (Fintype.card κ : ℝ≥0∞)⁻¹ * (Fintype.card β : ℝ≥0∞)⁻¹ * G p := by
    simp only [avg, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, mul_assoc]
  rw [two fun p => F (e p).1, e.tsum_eq fun p => (Fintype.card κ : ℝ≥0∞)⁻¹ * (Fintype.card β : ℝ≥0∞)⁻¹ * F p.1, ← two fun p => F p.1]
  simp only [avg_const]
theorem avg_comm {γ γ' : Type} (P : PMF γ) (P' : PMF γ') (x : γ → γ' → ℝ≥0∞) : avg P (fun a => avg P' (x a)) = avg P' fun b => avg P (x · b) := by
  simp only [avg, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]
theorem avg_sum {γ : Type} (P : PMF γ) (s : Finset ι) (x : ι → γ → ℝ≥0∞) : avg P (fun a => ∑ j ∈ s, x j a) = ∑ j ∈ s, avg P (x j) := by
  simp only [avg, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
variable [Fintype ι] [Fintype (ι → ι → β)]
/-- An entry of a uniform table meets a value that does not read it. -/
theorem hit (i l : ι) (φ : (ι → ι → β) → β) (h : ∀ K v, φ (update K i (update (K i) l v)) = φ K) :
    avg (unif (ι → ι → β)) (fun K => ind (K i l = φ K)) = (Fintype.card β : ℝ≥0∞)⁻¹ := by
  let s (p : (ι → ι → β) × β) : (ι → ι → β) × β := (update p.1 i (update (p.1 i) l p.2), p.1 i l)
  have inv : Involutive s := fun p => by simp [s]
  rw [← redraw inv.toPerm]
  simp only [Involutive.coe_toPerm, s, update_self, h]
  refine (congrArg _ (funext fun K => ?_)).trans (avg_const _ _)
  rw [avg, tsum_eq_single (φ K) fun b hb => by simp [ind, hb]]
  simp [ind]
/-- A uniform table names a value of the set E, or one value twice. -/
theorem named (E : Finset β) : avg (unif (ι → ι → β)) (fun K => ind ((∃ i l, K i l ∈ E) ∨ ∃ x y : ι × ι, x ≠ y ∧ K x.1 x.2 = K y.1 y.2)) ≤
    (Fintype.card ι ^ 2 * E.card + Fintype.card ι ^ 4 : ℕ) * (Fintype.card β : ℝ≥0∞)⁻¹ := by
  have one (x y : ι × ι) : avg (unif (ι → ι → β)) (fun K => ind (x ≠ y ∧ K x.1 x.2 = K y.1 y.2)) ≤ (Fintype.card β : ℝ≥0∞)⁻¹ := by
    by_cases c : x = y
    · simp [ind, c, avg]
    refine le_of_eq (Eq.trans (by simp only [ne_eq, c, not_false_eq_true, true_and]) (hit x.1 x.2 (fun K => K y.1 y.2) fun K v => ?_))
    by_cases a : y.1 = x.1
    · rw [a, update_self, update_of_ne fun b => c (Prod.ext a.symm b.symm)]
    · rw [update_of_ne a]
  calc _ ≤ avg (unif (ι → ι → β)) fun K => ∑ x ∈ (Finset.univ : Finset (ι × ι)) ×ˢ E, ind (K x.1.1 x.1.2 = x.2) +
        ∑ x : (ι × ι) × ι × ι, ind (x.1 ≠ x.2 ∧ K x.1.1 x.1.2 = K x.2.1 x.2.2) := avg_le fun K _ => by
        have yes {P : Prop} (h : P) : ind P = 1 := if_pos h
        by_cases h : (∃ i l, K i l ∈ E) ∨ ∃ x y : ι × ι, x ≠ y ∧ K x.1 x.2 = K y.1 y.2
        swap; · exact (if_neg h).le.trans zero_le
        rw [yes h]
        rcases h with ⟨i, l, m⟩ | ⟨x, y, n⟩
        · exact le_add_right ((yes rfl).ge.trans (Finset.single_le_sum (f := fun x : (ι × ι) × β => ind (K x.1.1 x.1.2 = x.2))
            (fun _ _ => zero_le) (a := ((i, l), K i l)) (by simp [m])))
        · exact le_add_left ((yes n).ge.trans (Finset.single_le_sum (f := fun x : (ι × ι) × ι × ι => ind (x.1 ≠ x.2 ∧ K x.1.1 x.1.2 = K x.2.1 x.2.2))
            (fun _ _ => zero_le) (Finset.mem_univ (x, y))))
    _ ≤ _ := by
      rw [avg_add, avg_sum, avg_sum, Finset.sum_congr rfl fun x _ => hit x.1.1 x.1.2 (fun _ => x.2) fun _ _ => rfl]
      refine (add_le_add le_rfl (Finset.sum_le_sum fun x _ => one x.1 x.2)).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
      push_cast; ring

end Refine.Glaze.Play.Names
