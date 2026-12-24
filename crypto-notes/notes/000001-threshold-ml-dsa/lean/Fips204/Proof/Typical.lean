import Fips204.Statement.Lattices
import Fips204.Proof.SamplersTable
import Fips204.Proof.SamplersRates
import Fips204.Proof.Transform
import Common.Ladder.Proof.StockLaw
/-! # ExpandA on random bytes gives a regular matrix -/
noncomputable section
namespace Fips204
open Common Finset
open scoped ENNReal

theorem Fair.mean_le {α : Type} [Fintype α] [Nonempty α] {law : PMF (Option α)} (h : Fair law univ) (φ : Option α → ℝ≥0∞) :
    mean law φ ≤ law none * φ none + mean (unif α) fun a => φ (some a) := by
  rw [mean, tsum_fintype, Fintype.sum_option, mean_unif, div_eq_mul_inv, sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun a _ => ?_)
  rw [(h a).1 (mem_univ a), card_univ, mul_comm, div_eq_mul_inv]
  exact mul_le_mul_right (mul_le_of_le_one_left' tsub_le_self) _
/-- The matrix out of the transform, on coefficients. -/
def outOf (c : Mat) : Mat := fun r s => (intt (Vector.ofFn (c r s))).get
theorem ofFn_get (w : Rq) : Vector.ofFn w.get = w := Vector.ext fun i hi => by rw [Vector.getElem_ofFn]; rfl
theorem get_ofFn (v : Fin 256 → Fq) : (Vector.ofFn v).get = v := funext fun _ => Vector.getElem_ofFn ..
def outOfEquiv : Mat ≃ Mat where
  toFun := outOf
  invFun c r s := (ntt (Vector.ofFn (c r s))).get
  left_inv c := funext fun r => funext fun s => by beta_reduce; rw [outOf, ofFn_get, ntt_intt, get_ofFn]
  right_inv c := funext fun r => funext fun s => by rw [outOf, ofFn_get, intt_ntt, get_ofFn]
theorem toMat_eq (A : Vector (Vector Rq 5) 6) : toMat A = outOf fun i => coeffs A[i] :=
  funext fun r => funext fun s => by rw [outOf, coeffs, ofFn_get]; rfl
/-- What one seed costs: 2 if ExpandA passes its bound, and 1 for an irregular matrix. -/
def cost : Option Mat → ℝ≥0∞ | none => 2 | some c => ind (1 < Regularity.fine (outOf c))
theorem cost_ge (o : Option (Vector (Vector Rq 5) 6)) :
    ind (1 < Regularity.fine ((o.map toMat).getD 0)) + ind (o = none) ≤ cost (o.map fun A i => coeffs A[i]) := by
  cases o with
  | none => exact (add_le_add (ind_le_one _) (ind_le_one _)).trans_eq one_add_one_eq_two
  | some A => rw [ind_neg (Option.some_ne_none A), add_zero, Option.map_some, Option.getD_some, toMat_eq]; rfl
theorem terms_eq (G : Bytes → ℕ → Fin 256) (b : Bound) : ENNReal.ofReal (irregular G b + matrixFails G b) =
    mean (unif Rho) fun rho => ind (1 < Regularity.fine (matrixOf G b rho)) +
      ind (expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn rho) = none) := by
  rw [irregular, matrixFails, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← mean_ind, ← mean_ind,
    ENNReal.ofReal_toReal (mean_ind_ne_top _ _), ENNReal.ofReal_toReal (mean_ind_ne_top _ _), mean_add, matrixLaw, mean_map']
theorem typicalExpand : TypicalExpand := fun b D n h1 h2 hD => by
  simp only [terms_eq]
  rw [mean_comm]
  refine mean_le _ fun rho _ => ?_
  obtain ⟨fair, miss⟩ := (Count.expands ml65 (.inr (.inl rfl)) b D n (List.ofFn rho)).1 h2 (hD rho)
  have one : nttOn b n [] none ≤ 1 / 2 ^ 256 := (Count.nttExact b n [] h2).1.trans_le (Count.rare.2.2.1 _ h1)
  have reg : mean (unif Mat) (fun c => cost (some c)) ≤ 1 / 2 ^ 395 :=
    (mean_unif_equiv outOfEquiv fun A => ind (1 < Regularity.fine A)).trans_le (one_div (2 ^ 395 : ℝ≥0∞) ▸ Ladder.irregular)
  have key := Fair.mean_le (α := Mat) fair cost
  refine le_trans ?_ (key.trans ((add_le_add (mul_le_mul_left (miss.trans (mul_le_mul_right one _)) _) reg).trans_eq ?_))
  · rw [onTable, onTable, mean_map', mean_map']
    exact mean_mono _ fun T _ => cost_ge _
  · rw [add_comm, cost, div_eq_mul_inv (60 : ℝ≥0∞), one_div (2 ^ 256 : ℝ≥0∞)]
    congr 1
    generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = x
    show ((6 : ℕ) : ℝ≥0∞) * (5 : ℕ) * x * 2 = _
    push_cast; ring
end Fips204
