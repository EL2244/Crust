import Gyre.Keyed.Witness.Steps
import Gyre.Engine.Witness.Key
/-! # Interpolation through the f + 1 seeded members gives back a polynomial of degree at most f -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {π : Primitives}

theorem coeff_poly (c : Engine.Poly p) (k : Fin (p.f + 1)) : c.poly.coeff k.val = c k := by
  simp only [Poly.poly, finsetSum_coeff, coeff_monomial]
  rw [sum_eq_single k (fun b _ hb => if_neg fun e => hb (Fin.ext e)) (by simp)]; simp
theorem seeded_card (ok : p.Ok) {M : Members p} (hM : p.f + 1 ≤ #{i | (M i).isSome}) (i : Party p) :
    (seeded M i).toFinset.card = p.f + 1 := by
  have nd : (((List.finRange p.N).rotate (i.val + 1)).filter fun l => (M l).isSome).Nodup :=
    (List.nodup_rotate.2 (List.nodup_finRange _)).filter _
  have len : (seeded M i).length = p.f + 1 := by
    rw [seeded, List.length_take, min_eq_left]
    rw [← List.toFinset_card_of_nodup nd]
    exact hM.trans (card_le_card fun l hl => by simpa using hl)
  rw [List.toFinset_card_of_nodup (l := seeded M i) (nd.sublist (List.take_sublist ..)), len]
/-- Interpolation through the seeded members gives back a polynomial of degree at most `f`. -/
theorem through_at (ok : p.Ok) {M : Members p} (hM : p.f + 1 ≤ #{i | (M i).isSome}) (i : Party p) (c : Engine.Poly p) :
    through M i (fun l => c.at l) = c := by
  have : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  let S := (seeded M i).toFinset
  have inj : Set.InjOn (point (p := p)) S := (point_injective ok.1).injOn
  have e : (∑ l ∈ S, C (c.at l) * ∏ m ∈ S.erase l, C (point l - point m)⁻¹ * (X - C (point m)) : Fq[X]) =
      Lagrange.interpolate S point (fun l => c.at l) := by
    rw [Lagrange.interpolate_apply]; simp [Lagrange.basis, Lagrange.basisDivisor]
  have d : c.poly.degree < #S := by
    rw [seeded_card ok hM]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le (Poly.natDegree_poly c))
  funext k
  show (∑ l ∈ S, C (c.at l) * ∏ m ∈ S.erase l, C (point l - point m)⁻¹ * (X - C (point m)) : Fq[X]).coeff k = c k
  rw [e, ← Lagrange.eq_interpolate_of_eval_eq _ inj d fun l _ => Poly.eval_poly c l, coeff_poly]
end Gyre.Keyed.Witness
