import Whiteout.Statement.Steer
import Common.Ladder.Proof.Ring
/-! # Masks cancel and shares recombine -/
noncomputable section
namespace Whiteout
open Common Classical Finset Function Polynomial
variable {N : ℕ}

instance : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
theorem place_inj (h : N < q) : Injective (place (N := N)) := fun i j e => by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact Fin.ext (by omega)

theorem lagrange_pow (h : N < q) (s : Session N) {e : ℕ} (he : e < #s.signers) :
    ∑ i ∈ s.signers, lagrange s i * place i ^ e = 0 ^ e := by
  have := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (s := s.signers) (v := place) (f := X ^ e) (place_inj h).injOn
    (by rw [degree_X_pow]; exact_mod_cast he))
  rw [eval_pow, eval_X, Lagrange.interpolate_apply, eval_finsetSum] at this
  rw [this]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm, Lagrange.basis, eval_prod, lagrange]
  refine congrArg _ (prod_congr (by congr!) fun j _ => ?_)
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub, ← neg_sub (place j), inv_neg]
  ring

theorem masks_cancel (S : Setting N) (R E) (s : Session N) (h : Disjoint s.signers S.corrupt) :
    ∑ i ∈ s.signers, maskOf S R E s i = 0 := by
  have e (i) : maskOf S R E s i = ∑ j ∈ s.signers, (if i < j then E.mask s (i, j) else 0) -
      ∑ j ∈ s.signers, (if j < i then E.mask s (j, i) else 0) := by
    unfold maskOf
    rw [← sum_filter, ← sum_filter]
    dsimp only
    congr 1 <;> exact sum_congr rfl fun j hj => by rw [if_neg (disjoint_left.1 h (mem_filter.1 hj).1)]
  simp only [e, sum_sub_distrib]
  rw [sum_comm, sub_self]

theorem scale_sum {ι : Type} (c : Fin 256 → ℤ) (t : Finset ι) (v : ι → Vec 5 Fq) :
    scale c (∑ i ∈ t, v i) = ∑ i ∈ t, scale c (v i) :=
  map_sum (AddMonoidHom.mk' (scale c) (Ladder.scale_add c)) v t

theorem recombines : Recombines := fun N S R E s s₁ a c hS hT hC hE => by
  have hq : N < q := by
    have h1 := hS.1
    have h2 := hS.2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h | h | h <;> rw [h] at h2 <;> exact h2.trans_lt (by decide)
  have h0 : 0 < S.T := (Nat.zero_le _).trans_lt hS.2.1
  rw [sum_add_distrib, masks_cancel S R E s hC, add_zero, ← scale_sum]
  congr 1
  have one := lagrange_pow hq s (e := 0) (by omega)
  simp only [pow_zero, mul_one] at one
  simp only [hE, smul_add, sum_add_distrib, smul_sum, smul_smul]
  rw [← sum_smul, one, one_smul, sum_comm, sum_eq_zero, add_zero]
  intro j _
  rw [← sum_smul, lagrange_pow hq s (by have := j.2; omega), zero_pow (by omega), zero_smul]
end Whiteout
