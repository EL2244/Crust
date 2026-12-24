import Common.Tools.Ring
/-! # The conjugate a* = a(X⁻¹), and inner products of ring products

The inner product of the coefficients of `a` and `b` is the constant coefficient of `a b*`. So `⟨x, c s⟩ = ⟨c, x s*⟩` and
`‖c s‖² = ⟨c c*, s s*⟩`: once `c` is public, both are linear in values that do not depend on `c`. -/
noncomputable section
namespace Common.Negacyclic
open Classical Finset Function
variable {S : Type} [CommRing S] {n : ℕ}

/-- The product of two elements. -/
def mul (a b : Fin 256 → S) (k : Fin 256) : S := ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * b e
/-- The conjugate `a* = a(X⁻¹)`. -/
def conj (a : Fin 256 → S) (m : Fin 256) : S := if m = 0 then a 0 else -a (-m)

theorem ringMul_eq (a : Fin 256 → S) (v : Vec n S) (j : Fin n) : ringMul a v j = mul a (elt v j) := rfl
theorem elt_scale_mul (c : Fin 256 → ℤ) (v : Vec n S) (j : Fin n) :
    elt (scale c v) j = mul (fun k => (c k : S)) (elt v j) := elt_scale c v j
theorem elt_scale_int (c : Fin 256 → ℤ) (v : Vec n ℤ) (j : Fin n) : elt (scale c v) j = mul c (elt v j) := elt_scale c v j
theorem ev_mul (a b : Fin 256 → S) : ev (mul a b) = ev a * ev b := by
  have := ev_ringMul (n := 1) a (fun i => b i.modNat) 0
  have e : elt (n := 1) (fun i => b i.modNat) 0 = b := funext fun k => by simp only [elt, modNat_pair]
  rw [← e, ← ringMul_eq]
  simpa only [e] using this
theorem mul_comm' (a b : Fin 256 → S) : mul a b = mul b a := ev_injective (by rw [ev_mul, ev_mul, mul_comm])
theorem mul_assoc' (a b c : Fin 256 → S) : mul (mul a b) c = mul a (mul b c) :=
  ev_injective (by simp only [ev_mul, mul_assoc])
theorem mul_add' (a b c : Fin 256 → S) : mul a (b + c) = mul a b + mul a c :=
  ev_injective (by simp only [ev_mul, ev_add, mul_add])
theorem map_mul' {S' : Type} [CommRing S'] (φ : S →+* S') (a f : Fin 256 → S) (k : Fin 256) :
    φ (mul a f k) = mul (fun i => φ (a i)) (fun i => φ (f i)) k := by
  simp only [mul, map_sum, map_mul, apply_ite φ, map_neg]

theorem conj_conj (a : Fin 256 → S) : conj (conj a) = a := funext fun m => by
  by_cases h : m = 0 <;> simp [conj, h]
theorem conj_add (a b : Fin 256 → S) : conj (a + b) = conj a + conj b := funext fun m => by
  by_cases h : m = 0 <;> simp [conj, h, add_comm]
theorem conj_zero_coeff (a : Fin 256 → S) : conj a 0 = a 0 := if_pos rfl
/-- The map `X ↦ X⁻¹ = -X^255` on the quotient ring. -/
def invert : Rg S →+* Rg S := AdjoinRoot.lift (AdjoinRoot.of _) (-ρ ^ 255) (by
  have : (-(ρ : Rg S) ^ 255) ^ 256 = -1 := by
    rw [Even.neg_pow ⟨128, rfl⟩, ← pow_mul, mul_comm, pow_mul, ρ_pow]; exact Odd.neg_one_pow ⟨127, rfl⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_one, Polynomial.eval₂_one, this, neg_add_cancel])
theorem invert_pow (k : ℕ) : invert ((ρ : Rg S) ^ k) * ρ ^ k = 1 := by
  have : invert (ρ : Rg S) = -ρ ^ 255 := AdjoinRoot.lift_root _
  rw [map_pow, this, ← mul_pow, neg_mul, ← pow_succ, ρ_pow, neg_neg, one_pow]
theorem ev_conj (a : Fin 256 → S) : ev (conj a) = invert (ev a) := by
  simp only [ev, map_sum, map_mul]
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun m _ => ?_
  have e : invert (AdjoinRoot.of _ (a m) : Rg S) = AdjoinRoot.of _ (a m) := AdjoinRoot.lift_of _
  simp only [Equiv.neg_apply, conj, neg_eq_zero, neg_neg, e]
  split_ifs with h
  · simp [h]
  · have h1 : (-m).val + m.val = 256 := by
      have := m.2; have : m.val ≠ 0 := fun e => h (Fin.ext e)
      rw [Fin.val_neg, if_neg h]; omega
    have h2 : (ρ : Rg S) ^ (-m).val * ρ ^ m.val = -1 := by rw [← pow_add, h1, ρ_pow]
    have h3 := invert_pow (S := S) m
    rw [map_neg]
    linear_combination (-AdjoinRoot.of _ (a m) * invert (ρ ^ m.val)) * h2 + (AdjoinRoot.of _ (a m) * ρ ^ (-m).val) * h3
theorem conj_mul (a b : Fin 256 → S) : conj (mul a b) = mul (conj a) (conj b) :=
  ev_injective (by simp only [ev_conj, ev_mul, map_mul])
/-- `a a*` is its own conjugate. -/
theorem conj_mul_conj (a : Fin 256 → S) : conj (mul a (conj a)) = mul a (conj a) := by
  rw [conj_mul, conj_conj, mul_comm']

/-- The inner product is the constant coefficient of `a b*`. -/
theorem dot_eq (a b : Fin 256 → S) : ∑ k, a k * b k = mul a (conj b) 0 := by
  rw [mul, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e = 0 <;> simp [conj, h]
/-- `⟨x, c s⟩ = ⟨c, x s*⟩`. -/
theorem dot_mul (x c s : Fin 256 → S) : ∑ k, x k * mul c s k = ∑ k, c k * mul x (conj s) k := by
  rw [dot_eq, dot_eq, ← conj_zero_coeff (mul c _)]
  refine congrFun (ev_injective ?_) 0
  simp only [conj_mul, conj_conj, ev_mul]; ring
/-- `⟨x, c s⟩ = ⟨c* x, s⟩`: the conjugate gives the adjoint. -/
theorem dot_mul_adjoint (x c s : Fin 256 → S) : ∑ k, x k * mul c s k = ∑ k, mul (conj c) x k * s k := by
  rw [dot_eq, dot_eq]
  refine congrFun (ev_injective ?_) 0
  simp only [conj_mul, ev_mul]; ring
/-- `⟨c s, c s'⟩ = ⟨c c*, s s'*⟩`. -/
theorem dot_mul_mul (c s s' : Fin 256 → S) :
    ∑ k, mul c s k * mul c s' k = ∑ k, mul c (conj c) k * mul s (conj s') k := by
  rw [dot_eq, dot_eq, ← conj_zero_coeff (mul (mul c (conj c)) _)]
  refine congrFun (ev_injective ?_) 0
  simp only [conj_mul, conj_conj, ev_mul]; ring

/-- A sum over the places of a vector, by element and coefficient. -/
theorem sum_places {M : Type} [AddCommMonoid M] (f : Fin (n * 256) → M) :
    ∑ p, f p = ∑ j, ∑ k, f (finProdFinEquiv (j, k)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
/-- For vectors, `⟨x, c s⟩ = ⟨c, ∑ x_j s_j*⟩`. -/
theorem dot_scale (c : Fin 256 → ℤ) (x s : Vec n S) :
    ∑ i, x i * scale c s i = ∑ k, (c k : S) * ∑ j, mul (elt x j) (conj (elt s j)) k := by
  simp only [mul_sum]
  rw [sum_places, sum_comm (γ := Fin 256)]
  refine sum_congr rfl fun j _ => ?_
  rw [← dot_mul, ← elt_scale_mul]; rfl
/-- For vectors, `‖c s‖² = ⟨c c*, ∑ s_j s_j*⟩`. -/
theorem dot_scale_scale (c : Fin 256 → ℤ) (s : Vec n S) : ∑ i, scale c s i ^ 2 =
    ∑ k, mul (fun k => (c k : S)) (conj fun k => (c k : S)) k * ∑ j, mul (elt s j) (conj (elt s j)) k := by
  simp only [mul_sum]
  rw [sum_places, sum_comm (γ := Fin 256)]
  refine sum_congr rfl fun j _ => ?_
  rw [← dot_mul_mul, ← elt_scale_mul]
  exact sum_congr rfl fun k _ => sq _
/-- For self-conjugate `a` and `b` over the integers, the inner product reads the coefficients 0 to 127 alone. -/
theorem dot_self_conj {a b : Fin 256 → ℤ} (ha : conj a = a) (hb : conj b = b) :
    ∑ k, a k * b k = a 0 * b 0 + 2 * ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, a k * b k := by
  have neg {f : Fin 256 → ℤ} (hf : conj f = f) {k : Fin 256} (hk : k ≠ 0) : f (-k) = -f k := by
    have := congrFun hf k; rw [conj, if_neg hk] at this; omega
  have mid : a 128 = 0 := by have := neg ha (k := 128) (by decide); rw [show (-128 : Fin 256) = 128 by decide] at this; omega
  have hi : ∑ k : Fin 256 with 129 ≤ k.val, a k * b k = ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, a k * b k := by
    refine sum_equiv (Equiv.neg _) (fun k => ?_) fun k hk => ?_
    · simp only [mem_filter, mem_univ, true_and, Equiv.neg_apply, Fin.val_neg]
      have := k.2
      split_ifs with h
      · subst h; simp
      · have : k.val ≠ 0 := fun e => h (Fin.ext e)
        omega
    · have : k ≠ 0 := by rintro rfl; simp at hk
      rw [Equiv.neg_apply, neg ha this, neg hb this]; ring
  have split (k : Fin 256) : a k * b k = (if k = 0 then a 0 * b 0 else 0) + (if 1 ≤ k.val ∧ k.val ≤ 127 then a k * b k else 0) +
      if 129 ≤ k.val then a k * b k else 0 := by
    by_cases h0 : k = 0
    · subst h0; simp
    have : k.val ≠ 0 := fun e => h0 (Fin.ext e)
    by_cases h1 : k = 128
    · subst h1; simp [mid]
    have : k.val ≠ 128 := fun e => h1 (Fin.ext e)
    rw [if_neg h0]
    split_ifs <;> first | ring1 | omega
  rw [sum_congr rfl fun k _ => split k, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter, hi]
  simp only [sum_filter, sum_ite_eq', mem_univ, if_true]
  ring
end Common.Negacyclic
