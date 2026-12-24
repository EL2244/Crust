import Common.Laws
import MoulinMajority.Model.CheckField
open Moulin
noncomputable section
namespace MoulinMajority.Check.Chk
open Classical Finset Polynomial
variable {ι K V : Type} [_root_.Field K] [Algebra Fp K] [AddCommGroup V] [Module K V] {s : Finset ι} {x : ι → Fp}

theorem weight_eq (s : Finset ι) (x : ι → Fp) (a : ι) (r : K) :
    weightAt s x a r = (Lagrange.basis s (fun j => algebraMap Fp K (x j)) a).eval r := by
  rw [weightAt, Lagrange.basis, eval_prod]
  refine prod_congr rfl fun b _ => ?_
  simp [Lagrange.basisDivisor, mul_comm]
theorem injOn_map (hx : Set.InjOn x s) : Set.InjOn (fun j => algebraMap Fp K (x j)) s :=
  fun _ ha _ hb e => hx ha hb ((algebraMap Fp K).injective e)
theorem through_eq (s : Finset ι) (x : ι → Fp) (v : ι → K) (r : K) :
    through s x v r = (Lagrange.interpolate s (fun j => algebraMap Fp K (x j)) v).eval r := by
  rw [through, Lagrange.interpolate_apply, eval_finsetSum]
  exact sum_congr rfl fun a _ => by rw [weight_eq, eval_mul, eval_C, smul_eq_mul, mul_comm]
theorem weight_self (hx : Set.InjOn x s) {a : ι} (ha : a ∈ s) : weightAt s x a (algebraMap Fp K (x a)) = 1 := by
  rw [weight_eq]; exact Lagrange.eval_basis_self (injOn_map hx) ha
theorem weight_other {a b : ι} (hab : a ≠ b) (hb : b ∈ s) : weightAt s x a (algebraMap Fp K (x b)) = 0 := by
  rw [weight_eq]; exact Lagrange.eval_basis_of_ne (v := fun j => algebraMap Fp K (x j)) hab hb
theorem through_at (hx : Set.InjOn x s) (v : ι → V) {a : ι} (ha : a ∈ s) : through s x v (algebraMap Fp K (x a)) = v a := by
  rw [through, sum_eq_single a (fun b _ h => by rw [weight_other h ha, zero_smul]) (fun h => absurd ha h),
    weight_self hx ha, one_smul]
theorem weight_map (s : Finset ι) (x : ι → Fp) (a : ι) (e : Fp) :
    weightAt s x a (algebraMap Fp K e) = algebraMap Fp K (weightAt s x a e) := by
  simp [weightAt, map_prod]
theorem through_map (s : Finset ι) (x : ι → Fp) (v : ι → K) (e : Fp) : through s x v e = through s x v (algebraMap Fp K e) :=
  sum_congr rfl fun a _ => by rw [weight_map, Algebra.smul_def, smul_eq_mul]
theorem natDegree_interpolate (hx : Set.InjOn x s) (v : ι → K) :
    (Lagrange.interpolate s (fun j => algebraMap Fp K (x j)) v).natDegree ≤ #s - 1 := by
  have h := Lagrange.degree_interpolate_lt (r := v) (injOn_map (K := K) hx)
  by_cases h0 : Lagrange.interpolate s (fun j => algebraMap Fp K (x j)) v = 0
  · rw [h0, natDegree_zero]; exact Nat.zero_le _
  · have := (natDegree_lt_iff_degree_lt h0).2 h; omega
theorem through_eval (hx : Set.InjOn x s) {p : K[X]} (hp : p.natDegree < #s) (r : K) :
    through s x (fun j => p.eval (algebraMap Fp K (x j))) r = p.eval r := by
  rw [through_eq, ← Lagrange.eq_interpolate (injOn_map hx) ((degree_le_natDegree).trans_lt (by exact_mod_cast hp))]
end MoulinMajority.Check.Chk
