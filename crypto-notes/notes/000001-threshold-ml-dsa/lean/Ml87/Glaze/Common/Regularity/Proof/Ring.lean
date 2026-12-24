import Ml87.Common.MLDSA
-- A copy of `Common.Regularity.Proof.Ring`, cut to what is used here, with no constant changed.
/-! # Evaluation at the roots of `X^256 + 1` -/
noncomputable section
namespace Common.Regularity
open Classical Finset
variable {n : ℕ}
namespace Ring

instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

/-- The value at x of the polynomial with coefficients a. -/
def ev (x : Fq) (a : Fin 256 → Fq) : Fq := ∑ k, a k * x ^ (k : ℕ)
/-- Root i of X^256 + 1. -/
def rt (i : Fin 256) : Fq := 1753 ^ (2 * (i : ℕ) + 1)

theorem zeta_pow : (1753 : Fq) ^ 256 = -1 := by decide +kernel

theorem rt_pow (i : Fin 256) : rt i ^ 256 = -1 := by
  rw [rt, ← pow_mul, mul_comm, pow_mul, zeta_pow]
  exact Odd.neg_one_pow ⟨i, rfl⟩

theorem zeta_order : orderOf (1753 : Fq) = 512 := by
  have h := orderOf_eq_prime_pow (p := 2) (n := 8) (x := (1753 : Fq))
    (by rw [show 2 ^ 8 = 256 from rfl, zeta_pow]; decide +kernel)
    (by rw [show 2 ^ (8 + 1) = 256 * 2 from rfl, pow_mul, zeta_pow]; simp)
  simpa using h

theorem rt_injective : Function.Injective rt := by
  intro i j h
  have hp : IsPrimitiveRoot (1753 : Fq) 512 := zeta_order ▸ IsPrimitiveRoot.orderOf (1753 : Fq)
  have := hp.pow_inj (i := 2 * (i : ℕ) + 1) (j := 2 * (j : ℕ) + 1) (by omega) (by omega) h
  exact Fin.ext (by omega)

theorem shift_pow {x : Fq} (hx : x ^ 256 = -1) (y : Fq) (m e : Fin 256) :
    (if e ≤ m + e then y else -y) * x ^ ((m + e : Fin 256) : ℕ) = y * x ^ (m : ℕ) * x ^ (e : ℕ) := by
  have hm := m.isLt
  have he := e.isLt
  rw [mul_assoc, ← pow_add]
  by_cases h : (m : ℕ) + e < 256
  · have h1 : ((m + e : Fin 256) : ℕ) = m + e := by rw [Fin.val_add]; omega
    rw [if_pos (by rw [Fin.le_def]; omega), h1]
  · have h1 : ((m + e : Fin 256) : ℕ) + 256 = m + e := by rw [Fin.val_add]; omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx]
    ring

theorem ev_injective : Function.Injective fun (a : Fin 256 → Fq) (i : Fin 256) => ev (rt i) a := by
  intro a b h
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero rt_injective fun i => ?_
  have hi : ev (rt i) a = ev (rt i) b := congrFun h i
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.2 hi

theorem eq_zero_iff_ev (a : Fin 256 → Fq) : a = 0 ↔ ∀ i, ev (rt i) a = 0 := by
  have h0 : ∀ i, ev (rt i) 0 = 0 := fun i => by simp [ev]
  exact ⟨fun h i => h ▸ h0 i, fun h => ev_injective (funext fun i => (h i).trans (h0 i).symm)⟩

end Ring
open _root_.Common.Regularity.Ring
end Common.Regularity
