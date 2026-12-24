import Sylvanite.Spec.Lemmas.Math.Quantum.Rt
import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
/-! Algebra of the compressed oracle's operators. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q}

/-- Squared length with a weight on each basis state. -/
noncomputable def wsq {B : Type} [Fintype B] (m : B → ℝ≥0∞) (ψ : Vec B) : ℝ≥0∞ :=
  ∑ b, m b * ‖ψ b‖ₑ ^ 2

theorem wsq_one {B : Type} [Fintype B] (ψ : Vec B) : wsq (fun _ => 1) ψ = nsq ψ := by
  simp [wsq, nsq]

open Classical in
theorem nsq_proj {B : Type} [Fintype B] (p : B → Prop) (ψ : Vec B) :
    nsq (proj p ψ) = wsq (fun b => if p b then 1 else 0) ψ :=
  Finset.sum_congr rfl fun b _ => by by_cases h : p b <;> simp [proj, h]

/-! ### One register -/

theorem star_vec (q : Q) (o : Option (R q)) : star (vec q o) = vec q o := by
  cases o <;> simp [vec]

theorem vec_some_sq (q : Q) (r r' : R q) :
    vec q (some r) * vec q (some r') = (Fintype.card (R q) : ℂ)⁻¹ := by
  have : ((√(Fintype.card (R q)) : ℝ) : ℂ) * (√(Fintype.card (R q)) : ℝ) = Fintype.card (R q) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  simp only [vec, neg_mul_neg, ← mul_inv, this]

theorem vec_sq (q : Q) : ∑ o : Option (R q), vec q o * vec q o = 2 := by
  have : (Fintype.card (R q) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_option]
  simp only [vec_some_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ this]
  norm_num [vec]

theorem enorm_vec_some (q : Q) (r : R q) :
    ‖vec q (some r)‖ₑ ^ 2 = (Fintype.card (R q) : ℝ≥0∞)⁻¹ := by
  rw [sq, ← enorm_mul, vec_some_sq, enorm_inv (by exact_mod_cast Fintype.card_ne_zero)]
  simp [← ofReal_norm]

/-- The reflection keeps the length of a vector on one register. -/
theorem reflect_norm (q : Q) (f : Option (R q) → ℂ) :
    nsq (fun o => f o - vec q o * ∑ o', vec q o' * f o') = nsq f := by
  rw [nsq_eq_ofReal, nsq_eq_ofReal]
  congr 1
  apply Complex.ofReal_injective
  set s := ∑ o', vec q o' * f o' with hs
  have hs' : ∑ o', vec q o' * star (f o') = star s := by
    rw [hs, star_sum]; exact Finset.sum_congr rfl fun o _ => by rw [star_mul', star_vec]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj']
  have : ∀ o, (f o - vec q o * s) * (starRingEnd ℂ) (f o - vec q o * s) =
      f o * star (f o) - star s * (vec q o * f o) - s * (vec q o * star (f o)) +
        s * star s * (vec q o * vec q o) := fun o => by
    rw [starRingEnd_apply, star_sub, star_mul', star_vec]; ring
  simp only [this]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hs, hs',
    vec_sq, starRingEnd_apply]
  ring

/-- Basis state `b` with `o` in the register of `x`. -/
abbrev put (b : Bas R M) (x : M.D) (o : Option (R x.1)) : Bas R M := (b.1, update b.2 x o)

@[simp] theorem put_put (b : Bas R M) (x o o') : put (put b x o) x o' = put b x o' := by simp [put]
@[simp] theorem put_self (b : Bas R M) (x) : put b x (b.2 x) = b := by simp [put]
theorem put_of_eq {b : Bas R M} {x o} (h : b.2 x = o) : put b x o = b := by simp [← h]

/-- A sum over the basis, register `x` innermost. -/
theorem sum_fibre {A : Type} [AddCommMonoid A] (x : M.D) (F : Bas R M → A) :
    ∑ b, F b = ∑ b : Bas R M, if (b.2 x).isNone then ∑ o, F (put b x o) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun b => (put b x none, b.2 x)) (fun p => put p.1 x p.2) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · rintro ⟨b, o⟩ h
    have h : b.2 x = none := by simpa using h
    simp [put_of_eq h]
  · intro b _; simp

theorem swap_apply (x : M.D) (ψ : Vec (Bas R M)) (b : Bas R M) :
    swap x ψ b = ψ b - vec x.1 (b.2 x) * ∑ o, vec x.1 o * ψ (put b x o) := rfl

theorem swap_put (x : M.D) (ψ : Vec (Bas R M)) (b : Bas R M) (o) :
    swap x ψ (put b x o) = ψ (put b x o) - vec x.1 o * ∑ o', vec x.1 o' * ψ (put b x o') := by
  simp [swap_apply]

theorem swap_swap (x : M.D) (ψ : Vec (Bas R M)) : swap x (swap x ψ) = ψ := by
  funext b
  rw [swap_apply, swap_apply]
  simp only [swap_put, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, vec_sq]
  ring

/-- `swap x` reads only the states that differ in register `x`. -/
theorem swap_congr {x : M.D} {ψ φ : Vec (Bas R M)} {b : Bas R M}
    (h : ∀ o, ψ (put b x o) = φ (put b x o)) : swap x ψ b = swap x φ b := by
  have := h (b.2 x)
  simp only [put, update_eq_self] at this
  simp only [swap_apply, h, this]

theorem wsq_swap (x : M.D) {m : Bas R M → ℝ≥0∞} (hm : ∀ b o, m (put b x o) = m b)
    (ψ : Vec (Bas R M)) : wsq m (swap x ψ) = wsq m ψ := by
  rw [wsq, wsq, sum_fibre x, sum_fibre x (fun b => m b * _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [hm, ← Finset.mul_sum, swap_put]
    exact congrArg _ (reflect_norm x.1 fun o => ψ (put b x o))
  · rfl

theorem nsq_swap (x : M.D) (ψ : Vec (Bas R M)) : nsq (swap x ψ) = nsq ψ := by
  rw [← wsq_one, wsq_swap x fun _ _ => rfl, wsq_one]

theorem put_comm {x y : M.D} (h : x ≠ y) (b : Bas R M) (o o') :
    put (put b x o) y o' = put (put b y o') x o := by simp [put, update_comm h]

theorem swap_comm (x y : M.D) (ψ : Vec (Bas R M)) : swap x (swap y ψ) = swap y (swap x ψ) := by
  by_cases h : x = y
  · rw [h]
  funext b
  simp only [swap_apply, update_of_ne h, update_of_ne (Ne.symm h), put_comm h, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Option (R y.1)))]
  simp only [mul_left_comm]
  ring

theorem swap_onW (x : M.D) (K) (ψ : Vec (Bas R M)) : swap x (onW K ψ) = onW K (swap x ψ) := by
  funext b
  simp only [swap_apply, onW, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := M.W))]
  simp only [mul_left_comm]

theorem swap_proj (x : M.D) {p : Bas R M → Prop} (hp : ∀ b o, p (put b x o) ↔ p b)
    (ψ : Vec (Bas R M)) : swap x (proj p ψ) = proj p (swap x ψ) := by
  classical
  funext b
  by_cases h : p b <;> simp [swap_apply, proj_apply, hp, h]

/-- On an empty register `swap` makes the uniform superposition. -/
theorem swap_empty {x : M.D} {ψ : Vec (Bas R M)} (h : ∀ b, b.2 x ≠ none → ψ b = 0) (b : Bas R M)
    (o) : swap x ψ (put b x o) = o.elim 0 fun r => -vec x.1 (some r) * ψ (put b x none) := by
  rw [swap_put, Fintype.sum_option, Finset.sum_eq_zero fun r _ => by rw [h _ (by simp), mul_zero]]
  cases o with
  | none => simp [vec]
  | some r => rw [h _ (by simp)]; simp [vec]

theorem take_apply (x : M.D) (r) (ψ : Vec (Bas R M)) (b : Bas R M) :
    take x r ψ b = if (b.2 x).isNone then ψ (put b x (some r)) else 0 := rfl

theorem wsq_take (x : M.D) {m : Bas R M → ℝ≥0∞} (hm : ∀ b o, m (put b x o) = m b)
    (ψ : Vec (Bas R M)) :
    ∑ r, wsq m (take x r ψ) + wsq m (proj (fun b => b.2 x = none) ψ) = wsq m ψ := by
  classical
  simp only [wsq]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, sum_fibre x (fun b => m b * ‖ψ b‖ₑ ^ 2)]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases h : b.2 x with
  | none =>
    have : put b x none = b := by simp [put, ← h]
    simp [take_apply, proj_apply, h, hm, this, add_comm]
  | some r => simp [take_apply, proj_apply, h]

theorem take_swap_of_ne {x y : M.D} (h : x ≠ y) (r) (ψ : Vec (Bas R M)) :
    take x r (swap y ψ) = swap y (take x r ψ) := by
  funext b
  cases e : b.2 x <;>
    simp [take_apply, swap_apply, e, update_of_ne h, update_of_ne (Ne.symm h), put_comm h]

theorem take_take {x y : M.D} (h : x ≠ y) (r r') (ψ : Vec (Bas R M)) :
    take x r (take y r' ψ) = take y r' (take x r ψ) := by
  funext b
  cases e : b.2 x <;> cases e' : b.2 y <;>
    simp [take_apply, e, e', update_of_ne h, update_of_ne (Ne.symm h), put_comm h]

theorem take_onW (x : M.D) (r) (K) (ψ : Vec (Bas R M)) :
    take x r (onW K ψ) = onW K (take x r ψ) := by
  funext b
  cases e : b.2 x <;> simp [take_apply, onW, e]

/-- Reading an empty register draws a uniform value and leaves the vector as it is. -/
theorem take_swap_empty {x : M.D} {ψ : Vec (Bas R M)} (h : ∀ b, b.2 x ≠ none → ψ b = 0) (r) :
    take x r (swap x ψ) = (-vec x.1 (some r)) • ψ := by
  funext b
  cases e : b.2 x with
  | none =>
    have : put b x none = b := by simp [put, ← e]
    simp [take_apply, e, swap_empty h, this]
  | some r' => simp [take_apply, e, h b (by simp [e])]

theorem wsq_onW {m : Db R M → ℝ≥0∞} (I : Instr M.W) (ψ : Vec (Bas R M)) :
    ∑ j, wsq (fun b => m b.2) (onW (I.K j) ψ) = wsq (fun b => m b.2) ψ := by
  have h : ∀ φ : Vec (Bas R M), wsq (fun b => m b.2) φ = ∑ db, m db * nsq fun w => φ (w, db) :=
    fun φ => by simp only [wsq, nsq, Finset.mul_sum]; rw [Fintype.sum_prod_type_right]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun db _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [nsq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← I.sum_sq fun w => ψ (w, db)]
  rfl

end Sylvanite.Quantum
