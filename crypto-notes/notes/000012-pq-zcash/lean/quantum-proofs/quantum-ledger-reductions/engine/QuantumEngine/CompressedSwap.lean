import QuantumEngine.NearCommutingProjectors
/-! A compressed cell: the swap C and the commutator lemma. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- One register of values V inside the basis states B. -/
structure Lens (B V : Type) where
  get : B → V
  set : B → V → B
  get_set : ∀ b v, get (set b v) = v
  set_set : ∀ b v v', set (set b v) v' = set b v'
  set_get : ∀ b, set b (get b) = b

namespace Lens
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] (ℓ : Lens B V)
/-- The matrix m acting on the register. -/
def op (m : Matrix V V ℂ) : Reg B ℂ →ₗ[ℂ] Reg B ℂ where
  toFun x := WithLp.toLp 2 fun b => ∑ v, m (ℓ.get b) v * x (ℓ.set b v)
  map_add' x y := by ext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext b; simp [Finset.mul_sum, mul_left_comm]
theorem op_ap (m : Matrix V V ℂ) (x : Reg B ℂ) (b : B) : ℓ.op m x b = ∑ v, m (ℓ.get b) v * x (ℓ.set b v) := rfl
theorem op_mul (m m' : Matrix V V ℂ) : ℓ.op m * ℓ.op m' = ℓ.op (m * m') := by
  ext x b
  simp only [Module.End.mul_apply, op_ap, ℓ.get_set, ℓ.set_set, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [mul_assoc]
theorem op_one : ℓ.op 1 = 1 := by
  ext x b; simp [op_ap, Matrix.one_apply, ℓ.set_get]
theorem flip {M : Type} [AddCommMonoid M] (f : B → V → M) :
    ∑ b, ∑ v, f (ℓ.set b v) (ℓ.get b) = ∑ b, ∑ v, f b v := by
  let s : B × V → B × V := fun p => (ℓ.set p.1 p.2, ℓ.get p.1)
  have hs : Function.Involutive s := fun p => by simp [s, ℓ.get_set, ℓ.set_set, ℓ.set_get]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hs.toPerm fun p => f p.1 p.2]
  rfl
theorem op_sym {m : Matrix V V ℂ} (h : ∀ v v', starRingEnd ℂ (m v v') = m v' v) : (ℓ.op m).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, op_ap, sum_inner, inner_sum]
  rw [← ℓ.flip]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
  simp [h, ℓ.get_set, ℓ.set_set, ℓ.set_get]; ring
theorem fibre [Nonempty V] {f g : B → ℝ} (h : ∀ b, ∑ v, f (ℓ.set b v) ≤ ∑ v, g (ℓ.set b v)) : ∑ b, f b ≤ ∑ b, g b := by
  have := Finset.sum_le_sum fun b (_ : b ∈ univ) => h b
  rw [ℓ.flip fun b _ => f b, ℓ.flip fun b _ => g b] at this
  simp only [Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast Fintype.card_pos)
theorem pj_op {p : B → Prop} (h : ∀ b v, p (ℓ.set b v) ↔ p b) (m : Matrix V V ℂ) : Commute (pj p) (ℓ.op m) := by
  ext x b
  by_cases k : p b <;> simp [Module.End.mul_apply, op_ap, pj_ap, h, k]
end Lens

theorem cs {V : Type} (s : Finset V) (w : V → ℝ) (u : V → ℂ) :
    ‖∑ y ∈ s, (w y : ℂ) * u y‖ ^ 2 ≤ (∑ y ∈ s, w y ^ 2) * ∑ y ∈ s, ‖u y‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun y => |w y|) fun y => ‖u y‖
/-- The commutator of [p] with w w† on one cell. -/
theorem one_class {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] (w : V → ℝ) (u : V → ℂ) :
    ∑ y0, ‖(w y0 : ℂ) * ((∑ y, if p y then (w y : ℂ) * u y else 0) - if p y0 then ∑ y, (w y : ℂ) * u y else 0)‖ ^ 2
      ≤ (∑ y ∈ univ.filter p, w y ^ 2) * (∑ y ∈ univ.filter fun y => ¬ p y, w y ^ 2) * ∑ y, ‖u y‖ ^ 2 := by
  have a := cs (univ.filter p) w u
  have b := cs (univ.filter fun y => ¬ p y) w u
  rw [← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not univ p,
    ← Finset.sum_filter_add_sum_filter_not univ p fun y => (w y : ℂ) * u y,
    ← Finset.sum_filter_add_sum_filter_not univ p fun y => ‖u y‖ ^ 2,
    Finset.sum_congr rfl (s₁ := univ.filter p) (g := fun y0 => w y0 ^ 2 * ‖∑ y ∈ univ.filter fun y => ¬ p y, (w y : ℂ) * u y‖ ^ 2)
      fun y hy => by simp [(mem_filter.1 hy).2, mul_pow],
    Finset.sum_congr rfl (s₁ := univ.filter fun y => ¬ p y) (g := fun y0 => w y0 ^ 2 * ‖∑ y ∈ univ.filter p, (w y : ℂ) * u y‖ ^ 2)
      fun y hy => by simp [(mem_filter.1 hy).2, mul_pow], ← Finset.sum_mul, ← Finset.sum_mul]
  have a' := mul_le_mul_of_nonneg_left a (show 0 ≤ ∑ y ∈ univ.filter fun y => ¬ p y, w y ^ 2 by positivity)
  have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ ∑ y ∈ univ.filter p, w y ^ 2 by positivity)
  linarith
theorem classes {V L : Type} [Fintype V] [Fintype L] [DecidableEq L] (f : V → L) (l0 : L) (w : V → ℝ)
    (h2 : ∑ y, w y ^ 2 ≤ 2) : ∑ l, (∑ y ∈ univ.filter fun y => f y = l, w y ^ 2) * (∑ y ∈ univ.filter fun y => ¬ f y = l, w y ^ 2)
      ≤ 4 * ∑ y ∈ univ.filter fun y => ¬ f y = l0, w y ^ 2 := by
  have le : ∀ s : Finset V, ∑ y ∈ s, w y ^ 2 ≤ 2 := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _).trans h2
  have e1 := Finset.sum_fiberwise univ f fun y => w y ^ 2
  have e2 := Finset.sum_filter_add_sum_filter_not univ (fun y => f y = l0) fun y => w y ^ 2
  rw [← Finset.add_sum_erase _ _ (mem_univ l0)] at e1 ⊢
  have a := mul_le_mul_of_nonneg_right (le (univ.filter fun y => f y = l0))
    (show 0 ≤ ∑ y ∈ univ.filter fun y => ¬ f y = l0, w y ^ 2 by positivity)
  have b := Finset.sum_le_sum fun l (_ : l ∈ univ.erase l0) => mul_le_mul_of_nonneg_left
    (le (univ.filter fun y => ¬ f y = l)) (show 0 ≤ ∑ y ∈ univ.filter fun y => f y = l, w y ^ 2 by positivity)
  rw [← Finset.sum_mul] at b
  linarith

section swap
variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
/-- ν = ⊥ − +. -/
def nu (v : Option Y) : ℝ := v.elim 1 fun _ => -(√(Fintype.card Y))⁻¹
/-- C = 1 − νν†, which swaps ⊥ and +. -/
def sw : Matrix (Option Y) (Option Y) ℂ := 1 - Matrix.of fun v v' => (nu v : ℂ) * nu v'
theorem cardY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
theorem nu_some (y : Y) : nu (some y) ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
  simp [nu]
theorem nu_sum : ∑ v : Option Y, nu v ^ 2 = 2 := by
  rw [Fintype.sum_option]; simp only [nu_some]
  simp [nu, (cardY (Y := Y)).ne']; norm_num
theorem sw_sq : (sw * sw : Matrix (Option Y) _ ℂ) = 1 := by
  have : (Matrix.of fun v v' : Option Y => (nu v : ℂ) * nu v') * (Matrix.of fun v v' => (nu v : ℂ) * nu v')
      = (Matrix.of fun v v' => (nu v : ℂ) * nu v') + Matrix.of fun v v' => (nu v : ℂ) * nu v' := by
    ext v v'
    have e : ∑ v : Option Y, (nu v : ℂ) ^ 2 = 2 := by exact_mod_cast nu_sum
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply]
    rw [← mul_two, ← e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [sw, mul_sub, sub_mul, sub_mul, this, one_mul, one_mul, mul_one]; abel
variable {B : Type} [Fintype B] (ℓ : Lens B (Option Y))
theorem sw_sym : (ℓ.op sw).IsSymmetric := ℓ.op_sym fun v v' => by
  simp only [sw, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, eq_comm (a := v'), map_sub, map_mul,
    Complex.conj_ofReal, mul_comm]
  split_ifs <;> simp
theorem sw_inv : ℓ.op sw * ℓ.op sw = 1 := by rw [ℓ.op_mul, sw_sq, ℓ.op_one]
theorem sw_uni : Uni (ℓ.op sw) := ⟨by rw [sym_adj (sw_sym ℓ), sw_inv], by rw [sym_adj (sw_sym ℓ), sw_inv]⟩
theorem sw_ap (x : Reg B ℂ) (b : B) : ℓ.op sw x b = x b - nu (ℓ.get b) * ∑ v, (nu v : ℂ) * x (ℓ.set b v) := by
  simp [Lens.op_ap, sw, sub_mul, Matrix.one_apply, ℓ.set_get, Finset.mul_sum, mul_assoc, mul_add]

open Classical in
/-- At most Γ values of the cell give another label than ⊥. -/
def Moves {L : Type} (lab : B → L) (Γ : ℝ) : Prop :=
  ∀ b, ((univ.filter fun y => lab (ℓ.set b (some y)) ≠ lab (ℓ.set b none)).card : ℝ) ≤ Γ
variable {ℓ} {L : Type} [Fintype L] {lab : B → L} {Γ : ℝ}
open Classical in
theorem near_sw (h : Moves ℓ lab Γ) (Γ0 : 0 ≤ Γ) : Near (fun l => pj fun b => lab b = l) (ℓ.op sw) (2 * √(Γ / Fintype.card Y)) := by
  refine ⟨by positivity, fun x => ?_⟩
  simp only [reg_norm]
  rw [Finset.sum_comm, Finset.mul_sum, mul_pow, Real.sq_sqrt (by positivity)]
  refine ℓ.fibre fun b => ?_
  rw [Finset.sum_comm, ← Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun l _ => le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    (one_class (fun v => lab (ℓ.set b v) = l) nu fun v => x (ℓ.set b v))) ?_
  · simp only [PiLp.sub_apply, pj_ap, sw_ap, ℓ.get_set, ℓ.set_set, mul_ite, mul_zero]
    congr 2
    split_ifs <;> ring
  · rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ((classes _ (lab (ℓ.set b none)) nu nu_sum.le).trans ?_) (by positivity)
    rw [Finset.sum_filter, Fintype.sum_option, if_neg (by simp), zero_add, ← Finset.sum_filter]
    simp only [nu_some, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (h b) (inv_pos.2 (cardY (Y := Y))).le
    rw [div_eq_mul_inv]; linarith
/-- O' = C O C for any unitary O that keeps the label. -/
theorem near_query (h : Moves ℓ lab Γ) (Γ0 : 0 ≤ Γ) {O : Reg B ℂ →ₗ[ℂ] Reg B ℂ} (u : Uni O)
    (c : ∀ l, Commute (pj fun b => lab b = l) O) :
    Near (fun l => pj fun b => lab b = l) (ℓ.op sw * O * ℓ.op sw) (4 * √(Γ / Fintype.card Y)) :=
  (((near_sw h Γ0).mul (Near.of_comm c) (sw_uni ℓ) u).mul (near_sw h Γ0) ((sw_uni ℓ).mul u) (sw_uni ℓ)).mono
    (le_of_eq (by ring))
end swap

end QueryEngine
