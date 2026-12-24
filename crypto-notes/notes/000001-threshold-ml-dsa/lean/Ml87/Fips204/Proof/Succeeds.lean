import Ml87.Fips204.Proof.Interface
-- A copy of `Fips204.Proof.Succeeds` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The weight of a hint as a count of places -/
namespace Fips204
open Finset
variable {p : Params} {X : Xof} {b : Bound} {n : ℕ}

theorem count_eq_card (w : R2) : w.count true = #{j : Fin 256 | w[j] = true} := by
  rw [← filter_length w, Finset.card_filter, Fin.sum_univ_def]
  generalize List.finRange 256 = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons, Fin.getElem_fin] at ih ⊢
    split_ifs <;> simp [ih, add_comm]

theorem weight_eq_card (h : Vector R2 n) : weight h = #{x : Fin n × Fin 256 | h[x.1][x.2] = true} := by
  have e : weight h = ∑ i : Fin n, h[i].count true := by
    rw [weight, Fin.sum_univ_def]; congr 1
    apply List.ext_getElem <;> simp
  rw [e, Finset.card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by rw [count_eq_card, Finset.card_filter]

end Fips204
