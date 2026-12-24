import Fips204.Proof.Interface
/-! # Assemble succeeds on a gap that the hints close -/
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

theorem assembleSucceeds : AssembleSucceeds := by
  intro p hp X b rho t1 A ct w1 c z e hrho ht hA hc hw hz happ he hcount
  obtain ⟨-, hpk⟩ := pk_trip (p := p) rho t1 hrho fun i j => by have := ht i j; omega
  rw [assemble_eq, if_neg (by omega), hpk]
  simp only [Option.mem_def] at hA hc
  simp only [hA, hc, Option.bind_some]
  rw [happ]
  have coef (i : Fin p.k) (j : Fin 256) := useHint_hintFor hp w1[i][j] e[i][j] (by have := hw i j; omega) (he i j)
  have v (i : Fin p.k) (j : Fin 256) : (add (modq (w1.map (·.map (· * (2 * p.gamma2))))) (modq e))[i][j] =
      ((w1[i][j] * (2 * p.gamma2) : ℤ) : Fq) + (e[i][j] : Fq) := by
    simp [add, modq, toRq]
  have back : Vector.zipWith (Vector.zipWith (useHint p)) (hintFor p w1 (add (modq (w1.map (·.map (· * (2 * p.gamma2))))) (modq e)))
      (add (modq (w1.map (·.map (· * (2 * p.gamma2))))) (modq e)) = w1 := by
    refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
    simp only [hintFor, Vector.getElem_zipWith]
    have := (coef ⟨i, hi⟩ ⟨j, hj⟩).1
    simp only [Fin.getElem_fin] at this v
    rw [v ⟨i, hi⟩ ⟨j, hj⟩]; exact this
  have few : weight (hintFor p w1 (add (modq (w1.map (·.map (· * (2 * p.gamma2))))) (modq e))) ≤ p.omega := by
    rw [weight_eq_card]
    refine le_trans (card_le_card fun x hx => ?_) hcount
    have hv := v x.1 x.2
    have hc := coef x.1 x.2
    simp only [mem_filter, mem_univ, true_and, hintFor, Fin.getElem_fin, Vector.getElem_zipWith, decide_eq_true_eq] at hx hv hc ⊢
    rw [hv] at hx
    exact hc.2 hx
  simp only [back, ne_eq, not_true_eq_false, if_false, gt_iff_lt, not_lt.2 few, Option.isSome_some]
end Fips204
