import Common.Tools.Ring
/-! # Evaluation at the 256 roots of X^256 + 1 modulo q

The ring `R_q` splits into 256 slots. Evaluation at a root turns products into products, and the 256 values fix the element. -/
noncomputable section
namespace Common.Slots
open Classical Finset Function
open Negacyclic (divNat_pair modNat_pair pair_div_mod shift_pow)
variable {n : ℕ}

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

theorem ext_ev {v w : Vec n Fq} (h : ∀ j i, ev (rt i) (elt v j) = ev (rt i) (elt w j)) : v = w := by
  funext c
  have := congrFun (ev_injective (funext (h c.divNat))) c.modNat
  simpa only [elt, pair_div_mod] using this

theorem ev_sub (x : Fq) (a b : Fin 256 → Fq) : ev x (a - b) = ev x a - ev x b := by
  simp only [ev, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem add_app (A B : Mat) (v : Vec 5 Fq) : Mat.app (A + B) v = A.app v + B.app v := by
  funext c
  simp only [Mat.app, ringMul, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- A polynomial that vanishes at the roots in J, and whose coefficients vanish from place |J| on, is zero. -/
theorem zero_of_roots (J : Finset (Fin 256)) (f : Fin 256 → Fq) (h : ∀ i ∈ J, ev (rt i) f = 0)
    (h0 : ∀ k : Fin 256, #J ≤ k.val → f k = 0) : f = 0 := by
  set p : Polynomial Fq := ∑ k : Fin 256, Polynomial.monomial k.val (f k) with hp
  have hc : ∀ k : Fin 256, p.coeff k = f k := by
    intro k
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj, sum_ite_eq', mem_univ, if_true]
  have hd : p.degree < #(J.image rt) := by
    rw [card_image_of_injective _ rt_injective, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine sum_eq_zero fun k _ => ?_
    split_ifs with e
    · exact h0 k (by omega)
    · rfl
  have hz : p = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _ hd fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    simpa only [hp, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ev] using h i hi
  funext k
  rw [← hc, hz]; rfl

/-- Any coefficients from place |J| on extend to a polynomial that vanishes at the roots in J. -/
theorem extend_roots (J : Finset (Fin 256)) (x : Fin 256 → Fq) :
    ∃ f : Fin 256 → Fq, (∀ i ∈ J, ev (rt i) f = 0) ∧ ∀ k : Fin 256, #J ≤ k.val → f k = x k := by
  set p := Lagrange.interpolate J rt fun i => ev (rt i) x with hp
  have hd : p.degree < #J := Lagrange.degree_interpolate_lt _ rt_injective.injOn
  have hJ : #J ≤ 256 := by simpa using card_le_univ J
  refine ⟨x - fun k : Fin 256 => p.coeff k, fun i hi => ?_, fun k hk => ?_⟩
  · have h1 : p.eval (rt i) = ev (rt i) x := Lagrange.eval_interpolate_at_node _ rt_injective.injOn hi
    have h2 : p.natDegree < 256 := by
      by_cases hz : p = 0
      · simp [hz]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hz).2 (hd.trans_le (by exact_mod_cast hJ))
    rw [ev_sub, ← h1, Polynomial.eval_eq_sum_range' h2, sum_range, sub_eq_zero]
    rfl
  · have : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt (hd.trans_le (by exact_mod_cast hk))
    simp [this]

/-- The roots at which all five elements of v vanish. -/
def zeros (v : Vec 5 Fq) : Finset (Fin 256) := {i | ∀ j, ev (rt i) (elt v j) = 0}

/-- Some matrix sends v to a vector with any given coefficients from place |zeros v| on, in each element. -/
theorem reach (v : Vec 5 Fq) (x : Vec 6 Fq) :
    ∃ B : Mat, ∀ k : Fin (6 * 256), #(zeros v) ≤ k.modNat.val → B.app v k = x k := by
  choose f hf hx using fun r => extend_roots (zeros v) (elt x r)
  have hj : ∀ i, ∃ j, i ∉ zeros v → ev (rt i) (elt v j) ≠ 0 := by
    intro i
    by_cases h : i ∈ zeros v
    · exact ⟨0, fun h' => (h' h).elim⟩
    · simp only [zeros, mem_filter, mem_univ, true_and, not_forall] at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j, fun _ => hj⟩
  choose J hJ using hj
  let B : Mat := fun r j => evE.symm fun i => if j = J i then ev (rt i) (f r) / ev (rt i) (elt v j) else 0
  have hB : ∀ r, elt (B.app v) r = f r := by
    intro r
    refine ev_injective (funext fun i => ?_)
    show ev (rt i) (elt (B.app v) r) = ev (rt i) (f r)
    have e : ∀ j, ev (rt i) (B r j) = if j = J i then ev (rt i) (f r) / ev (rt i) (elt v j) else 0 := fun j =>
      (evE_apply _ i).symm.trans (congrFun (evE.apply_symm_apply _) i)
    simp only [ev_elt_app (rt_pow i), e, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    by_cases h : i ∈ zeros v
    · rw [hf r i h]; simp
    · exact div_mul_cancel₀ _ (hJ i h)
  refine ⟨B, fun k hk => ?_⟩
  have h1 := congrFun (hB k.divNat) k.modNat
  have h2 := hx k.divNat k.modNat hk
  simp only [elt, pair_div_mod] at h1 h2
  rw [h1, h2]

end Common.Slots
