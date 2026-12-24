import Flurry.Proof.LineAlg
import Common.Basic
import Common.Prog
/-! # Proofs of Deals, Sums and Rebuilds -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Polynomial
variable {n : ℕ}

/-- Coordinate k of dealt is the value at party j of the interpolating polynomial of coordinate k. -/
def dealtPoly (t : ℕ) (i : Fin n) (s : Share) (u : Fin n → Share) (k : Fin (5 * 256)) : Fq[X] :=
  Lagrange.interpolate (insertNone (free t i)) node (fun a => a.elim s u k)

theorem dealt_apply (t : ℕ) (i : Fin n) (s : Share) (u : Fin n → Share) (j : Fin n) (k : Fin (5 * 256)) :
    dealt t i s u j k = ∑ a ∈ insertNone (free t i), basis (insertNone (free t i)) a (node (some j)) * a.elim s u k := by
  simp only [dealt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem dealt_eq_eval (t : ℕ) (i : Fin n) (s : Share) (u : Fin n → Share) (j : Fin n) (k : Fin (5 * 256)) :
    dealt t i s u j k = (dealtPoly t i s u k).eval (node (some j)) := by
  rw [dealt_apply, dealtPoly, Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_mul, eval_C, basis_eq, mul_comm]

theorem dealtPoly_degree (hn : n < q) (t : ℕ) (i : Fin n) (ht : 0 < t) (htn : t ≤ n) (s : Share) (u : Fin n → Share)
    (k : Fin (5 * 256)) : (dealtPoly t i s u k).degree < t := by
  have h := Lagrange.degree_interpolate_lt (r := fun a => a.elim s u k) (node_injOn hn (insertNone (free t i)))
  rw [card_insertNone, card_free t i (by omega)] at h
  have : t - 1 + 1 = t := by omega
  rw [this] at h; exact h

/-- The dealt polynomial moves by L s when every stream moves by L(j) s. -/
theorem dealt_shift (hn : n < q) (t : ℕ) (C : Finset (Fin n)) (hC : #C < t) (htn : t ≤ n) (i : Fin n) (s : Share)
    (u : Fin n → Share) (j : Fin n) :
    dealt t i s (fun j => u j + line C j • s) j = dealt t i 0 u j + line C j • s := by
  funext k
  rw [dealt_apply, Pi.add_apply, dealt_apply, Pi.smul_apply, smul_eq_mul]
  have hP : (linePoly C).degree < #(insertNone (free t i)) := by
    rw [linePoly_degree hn, card_insertNone, card_free t i (by omega)]; exact_mod_cast (by omega : #C < t - 1 + 1)
  have hsum := interp_eval hn (insertNone (free t i)) (linePoly C) hP (node (some j))
  rw [← line_eq] at hsum
  have split : ∀ a ∈ insertNone (free t i), basis (insertNone (free t i)) a (node (some j)) *
      a.elim s (fun j => u j + line C j • s) k =
      basis (insertNone (free t i)) a (node (some j)) * a.elim 0 u k +
      basis (insertNone (free t i)) a (node (some j)) * (linePoly C).eval (node a) * s k := by
    intro a _
    rcases a with _ | a
    · simp [linePoly_zero hn, node_none]
    · simp only [Option.elim_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← line_eq]; ring
  rw [sum_congr rfl split, sum_add_distrib, ← sum_mul, hsum]

theorem streams_shift (C : Finset (Fin n)) (known v : Fin n → Share) (s : Share) :
    streams C known (fun j => v j + line C j • s) = fun j => streams C known v j + line C j • s := by
  funext j
  by_cases hj : j ∈ C
  · simp [streams, hj, line_corrupt C hj]
  · simp [streams, hj]

theorem unif_map_equiv {α β : Type} [Fintype α] [Nonempty α] (e : α ≃ α) (f : α → β) :
    f <$> unif α = (fun a => f (e a)) <$> unif α := by
  show (unif α).map f = (unif α).map (f ∘ e)
  rw [← PMF.map_comp]; congr 1
  ext a; simp only [PMF.map_apply, unif, PMF.uniformOfFintype_apply]
  rw [tsum_eq_single (e.symm a) fun b hb => if_neg fun h => hb (by rw [h, Equiv.symm_apply_apply])]
  simp

theorem deals : Deals := by
  intro n t C hn hC htn i s known
  rw [unif_map_equiv (Equiv.addRight (fun j => line C j • s))]
  congr 1; funext v
  have hv : (Equiv.addRight (fun j => line C j • s)) v = fun j => v j + line C j • s := rfl
  rw [hv, streams_shift]
  refine Prod.ext ?_ rfl
  funext j
  simp only [padded]
  rw [dealt_shift hn t C hC htn]
  abel

theorem sums : Sums := by
  intro n t C S hn hC hS
  have hdeg : (linePoly C).degree < #S := by rw [linePoly_degree hn]; exact_mod_cast (by omega : #C < #S)
  have h := weight_sum hn S (linePoly C) hdeg
  rw [linePoly_zero hn] at h
  simp only [← line_eq] at h
  rw [← h]
  refine sum_subset sdiff_subset fun x hx hx' => ?_
  have : x ∈ C := by simp only [mem_sdiff, not_and, not_not] at hx'; exact hx' hx
  rw [line_corrupt C this, mul_zero]

theorem rebuilds : Rebuilds := by
  intro n t i s u hn ht htn
  refine ⟨fun S hS => ?_, card_free t i (by omega), fun j hj => ?_⟩
  · funext k
    rw [Finset.sum_apply]
    have hs : ∀ j, (weight S j • (padded t i s u j + u j)) k =
        weight S j * (dealtPoly t i s u k).eval (node (some j)) := by
      intro j; rw [Pi.smul_apply, smul_eq_mul, ← dealt_eq_eval]; simp [padded]
    simp only [hs]
    rw [weight_sum hn S _ (lt_of_lt_of_le (dealtPoly_degree hn t i ht htn s u k) (by exact_mod_cast hS))]
    have := Lagrange.eval_interpolate_at_node (r := fun a => a.elim s u k) (node_injOn hn (insertNone (free t i)))
      (i := none) (by simp)
    simpa [node_none, dealtPoly] using this
  · funext k
    simp only [padded, Pi.sub_apply, Pi.zero_apply]
    rw [dealt_eq_eval, dealtPoly, Lagrange.eval_interpolate_at_node _ (node_injOn hn _) (by simpa using hj)]
    simp
end Flurry
