import Sylvanite.Spec.Ntt
import Sylvanite.Spec.Lemmas.Eqns.Spec.Ntt
/-!
Bit reversal `brv` is bounded and injective, so NTT points are distinct. Evaluation maps on the negacyclic ring; the
NTT is bijective over a field with -1 ≠ 1 when N = 2^logn.
-/
open Polynomial
namespace Sylvanite

theorem brv_lt (n k : ℕ) : brv n k < 2 ^ n := by
  induction n generalizing k with
  | zero => simp [brv]
  | succ n ih =>
    have := ih (k / 2)
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp only [brv, h, pow_succ] <;> omega

theorem brv_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : brv n a = brv n b) : a = b := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    have h1 := brv_lt n (a / 2)
    have h2 := brv_lt n (b / 2)
    have h3 := @ih (a / 2) (b / 2) (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one a with e | e <;>
      rcases Nat.mod_two_eq_zero_or_one b with f | f <;> simp only [brv, e, f] at h <;> omega

/-- The points of the transform are distinct. -/
theorem nttPoint_inj {F : Type} [CommRing F] (h2 : (-1 : F) ≠ 1) {logn : ℕ} {ψ : F}
    (h : ψ ^ 2 ^ logn = -1) {i j : ℕ} (hi : i < 2 ^ logn) (hj : j < 2 ^ logn)
    (e : nttPoint logn ψ i = nttPoint logn ψ j) : i = j := by
  have ho : orderOf ψ = 2 ^ (logn + 1) :=
    orderOf_eq_prime_pow (by rw [h]; exact h2) (by rw [pow_succ, pow_mul, h]; simp)
  have h1 := brv_lt logn i
  have h3 := brv_lt logn j
  have := pow_injOn_Iio_orderOf (x := ψ) (by simp only [Set.mem_Iio, ho]; omega)
    (by simp only [Set.mem_Iio, ho]; omega) e
  exact brv_inj hi hj (by omega)

namespace Neg
variable {A B : Type} [CommRing A] [CommRing B] {N : ℕ}

theorem evalAt_mk (f : A →+* B) (y : B) (hy : y ^ N = -1) (p : A[X]) :
    evalAt f y hy (AdjoinRoot.mk _ p) = p.eval₂ f y := AdjoinRoot.lift_mk _ _

theorem evalAt_x (f : A →+* B) (y : B) (hy : y ^ N = -1) : evalAt f y hy (x A N) = y :=
  AdjoinRoot.lift_root _

theorem evalAt_of (f : A →+* B) (y : B) (hy : y ^ N = -1) (c : A) :
    evalAt f y hy (AdjoinRoot.of _ c) = f c := AdjoinRoot.lift_of _

theorem evalAt_smul (f : A →+* B) (y : B) (hy : y ^ N = -1) (c : A) (a : Neg A N) :
    evalAt f y hy (c • a) = f c * evalAt f y hy a := by
  rw [Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, evalAt_of]

theorem evalAt_ofCoeff (f : A →+* B) (y : B) (hy : y ^ N = -1) (c : Fin N → A) :
    evalAt f y hy (ofCoeff c) = ∑ i, f (c i) * y ^ (i : ℕ) := by
  simp [ofCoeff, evalAt_smul, evalAt_x]

theorem ntt_apply (logn : ℕ) (ψ : A) (h : ψ ^ N = -1) (a : Neg A N) (i : Fin N) :
    ntt logn ψ h a i = evalAt (RingHom.id A) (nttPoint logn ψ i) (nttPoint_pow logn h i) a := rfl

theorem ntt_mk (logn : ℕ) (ψ : A) (h : ψ ^ N = -1) (p : A[X]) (i : Fin N) :
    ntt logn ψ h (AdjoinRoot.mk _ p) i = p.eval (nttPoint logn ψ i) := by
  rw [ntt_apply, evalAt_mk, eval₂_id]

/-- The transform is a bijection onto the value vectors. -/
theorem ntt_bijective {F : Type} [Field F] (h2 : (-1 : F) ≠ 1) {logn : ℕ} (hN : N = 2 ^ logn)
    (ψ : F) (h : ψ ^ N = -1) : Function.Bijective (ntt logn ψ h) := by
  have : NeZero N := ⟨by rw [hN]; positivity⟩
  have inj : Set.InjOn (fun i : Fin N => nttPoint logn ψ i) (Finset.univ : Finset (Fin N)) :=
    fun i _ j _ e => Fin.ext (nttPoint_inj h2 (hN ▸ h) (hN ▸ i.2) (hN ▸ j.2) e)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    have : rep a = 0 := eq_zero_of_degree_lt_of_eval_index_eq_zero _ inj
      (by simpa using degree_rep a) fun i _ => by
        rw [← ntt_mk logn ψ h, mk_rep, ha]; rfl
    rw [← mk_rep a, this, map_zero]
  · intro v
    refine ⟨AdjoinRoot.mk _ (Lagrange.interpolate Finset.univ (fun i : Fin N => nttPoint logn ψ i) v),
      funext fun i => ?_⟩
    rw [ntt_mk]; exact Lagrange.eval_interpolate_at_node v inj (Finset.mem_univ i)

variable [NeZero N]

theorem coeff_x_pow (k i : Fin N) : coeff (x A N ^ (k : ℕ)) i = if i = k then 1 else 0 := by
  rw [coeff_apply, rep_x_pow, coeff_X_pow]; simp [Fin.val_inj]

end Neg

end Sylvanite
