import Common.Regularity.Statement
/-! # Linearity of `A v`, and evaluation at the roots of `X^256 + 1`

Evaluation at a root turns the ring product into a product in `Fq`. Evaluation at all 256 roots is a bijection of
`Fin 256 → Fq`, since the roots are distinct. -/
noncomputable section
namespace Common.Regularity
open Classical Finset
variable {n : ℕ}
namespace Ring

/-- `Mat.app` as a linear map in the vector. -/
def appL (A : Mat) : Vec 5 Fq →ₗ[Fq] Vec 6 Fq where
  toFun v := A.app v
  map_add' v w := by funext c; simp only [Mat.app, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r v := by
    funext c; simp only [Mat.app, ringMul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]
theorem ringMul_left_add (a b : Fin 256 → Fq) (v : Vec n Fq) (j : Fin n) (k : Fin 256) :
    ringMul (a + b) v j k = ringMul a v j k + ringMul b v j k := by
  simp only [ringMul, Pi.add_apply, ← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [add_comm]
/-- `Mat.app` as an additive map in the matrix. -/
def appLeft (v : Vec 5 Fq) : Mat →+ Vec 6 Fq where
  toFun A := A.app v
  map_zero' := by funext c; simp [Mat.app, ringMul]
  map_add' A B := by
    funext c; simp only [Mat.app, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => ringMul_left_add _ _ v j c.modNat

instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

/-- The value at x of the polynomial with coefficients a. -/
def ev (x : Fq) (a : Fin 256 → Fq) : Fq := ∑ k, a k * x ^ (k : ℕ)
/-- Element j of a vector of ring elements. -/
def elt {S : Type} (v : Vec n S) (j : Fin n) : Fin 256 → S := fun e => v (finProdFinEquiv (j, e))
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

theorem divNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).divNat = j :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, e))
theorem modNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).modNat = e :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, e))
theorem pair_div_mod (i : Fin (n * 256)) : finProdFinEquiv (i.divNat, i.modNat) = i :=
  finProdFinEquiv.apply_symm_apply i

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

/-- Evaluation at a root turns the ring product into a product. -/
theorem ev_ringMul {x : Fq} (hx : x ^ 256 = -1) (a : Fin 256 → Fq) (v : Vec n Fq) (j : Fin n) :
    ev x (fun k => ringMul a v j k) = ev x a * ev x (elt v j) := by
  simp only [ev, ringMul, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun m e : Fin 256 => a m * x ^ (m : ℕ) * (elt v j e * x ^ (e : ℕ)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, elt]
  rw [mul_right_comm, shift_pow hx]
  ring

theorem ev_sum {ι : Type} (s : Finset ι) (x : Fq) (f : ι → Fin 256 → Fq) :
    ev x (fun k => ∑ j ∈ s, f j k) = ∑ j ∈ s, ev x (f j) := by
  simp only [ev, sum_mul]
  exact sum_comm

theorem ev_elt_app {x : Fq} (hx : x ^ 256 = -1) (A : Mat) (v : Vec 5 Fq) (r : Fin 6) :
    ev x (elt (A.app v) r) = ∑ j, ev x (A r j) * ev x (elt v j) := by
  have : elt (A.app v) r = fun k => ∑ j, ringMul (A r j) v j k := by
    funext k; simp only [elt, Mat.app, divNat_pair, modNat_pair]
  rw [this, ev_sum]
  exact sum_congr rfl fun j _ => ev_ringMul hx _ v j

theorem ev_injective : Function.Injective fun (a : Fin 256 → Fq) (i : Fin 256) => ev (rt i) a := by
  intro a b h
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero rt_injective fun i => ?_
  have hi : ev (rt i) a = ev (rt i) b := congrFun h i
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.2 hi

/-- Evaluation at the 256 roots, as a bijection. -/
def evE : (Fin 256 → Fq) ≃ (Fin 256 → Fq) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 ev_injective)

theorem evE_apply (a : Fin 256 → Fq) (i : Fin 256) : evE a i = ev (rt i) a := rfl

theorem eq_zero_iff_ev (a : Fin 256 → Fq) : a = 0 ↔ ∀ i, ev (rt i) a = 0 := by
  have h0 : ∀ i, ev (rt i) 0 = 0 := fun i => by simp [ev]
  exact ⟨fun h i => h ▸ h0 i, fun h => ev_injective (funext fun i => (h i).trans (h0 i).symm)⟩

theorem ext_ev {v w : Vec n Fq} (h : ∀ j i, ev (rt i) (elt v j) = ev (rt i) (elt w j)) : v = w := by
  funext c
  have := congrFun (ev_injective (funext (h c.divNat))) c.modNat
  simpa only [elt, pair_div_mod] using this

end Ring
open _root_.Common.Regularity.Ring
theorem app_add (A : Mat) (v w : Vec 5 Fq) : A.app (v + w) = A.app v + A.app w := (appL A).map_add v w
theorem app_sub (A : Mat) (v w : Vec 5 Fq) : A.app (v - w) = A.app v - A.app w := (appL A).map_sub v w
theorem app_zero (A : Mat) : A.app (0 : Vec 5 Fq) = 0 := (appL A).map_zero
theorem app_smul (A : Mat) (r : Fq) (v : Vec 5 Fq) : A.app (r • v) = r • A.app v := (appL A).map_smul r v
theorem app_sum {ι : Type} (s : Finset ι) (A : Mat) (v : ι → Vec 5 Fq) :
    A.app (∑ i ∈ s, v i) = ∑ i ∈ s, A.app (v i) := map_sum (appL A) v s
theorem add_app (A B : Mat) (v : Vec 5 Fq) : (A + B).app v = A.app v + B.app v := (appLeft v).map_add A B
theorem zero_app (v : Vec 5 Fq) : Mat.app 0 v = 0 := (appLeft v).map_zero
end Common.Regularity
