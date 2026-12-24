import Quantum.Witness.RangeClaims
import Quantum.Proof.BaseForm
/-! # One quantum call on two points: the registers, the operations and Born's chances -/
noncomputable section
namespace Quantum.Range.Wit
open Classical Common Matrix Finset

abbrev regs (V : Type) [Fintype V] [AddCommGroup V] : Regs := { X := Bool, V := V, W := Unit, K := 1 }
variable {V : Type} [Fintype V] [AddCommGroup V]
theorem sum_basis {M : Type} [AddCommMonoid M] (F : Bool → V → M) :
    ∑ z : (regs V).Basis, F (z.1 0) (z.2.1 0) = ∑ x, ∑ w, F x w := by
  rw [← Fintype.sum_prod_type' F]
  exact Fintype.sum_equiv ⟨fun z => (z.1 0, z.2.1 0), fun y => (fun _ => y.1, fun _ => y.2, ()),
    fun z => Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) rfl),
    fun _ => rfl⟩ _ _ fun _ => rfl
theorem basis_eq (z z' : (regs V).Basis) : z = z' ↔ z.1 0 = z'.1 0 ∧ z.2.1 0 = z'.2.1 0 :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h.1)
    (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h.2) rfl)⟩
/-- The root of 1/2. -/
def amp : ℂ := (√(1 / 2) : ℝ)
theorem amp_sq : ‖amp‖ ^ 2 = 1 / 2 := by
  rw [amp, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
/-- Both inputs with equal amplitudes, and the answer 0. -/
def start : (regs V).Basis → ℂ := fun z => if z.2.1 0 = 0 then amp else 0
/-- The entries of the two projectors on the input. -/
def sign (o : Fin 2) (x x' : Bool) : ℂ := if o = 0 ∨ x = x' then 1 / 2 else -1 / 2
def op (o : Fin 2) : Matrix (regs V).Basis (regs V).Basis ℂ := fun z z' => if z.2.1 0 = z'.2.1 0 then sign o (z.1 0) (z'.1 0) else 0
theorem mass_start : mass (start (V := V)) = 1 := by
  refine (sum_basis fun _ w => ‖if w = 0 then amp else 0‖ ^ 2).trans ?_
  simp [apply_ite (fun c : ℂ => ‖c‖ ^ 2), amp_sq]
/-- The clause of Caps on operations. -/
def Kraus {S : Regs} {m : ℕ} (A : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) : Prop := ∑ i, (A i)ᴴ * A i = 1
theorem kraus_of {S : Regs} {m : ℕ} {A : Fin (m + 1) → Matrix S.Basis S.Basis ℂ}
    (h : ∀ z z', ∑ i, ∑ y, star (A i y z) * A i y z' = @ite _ (z = z') (propDecidable _) 1 0) : Kraus A := by
  unfold Kraus; ext z z'
  rw [Matrix.sum_apply, Matrix.one_apply]
  refine Eq.trans ?_ ((h z z').trans (by congr))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
theorem keeps : Kraus (S := regs V) (op (V := V)) := by
  refine kraus_of fun z z' => ?_
  have e (i : Fin 2) : ∑ y, star (op (V := V) i y z) * op (V := V) i y z' = ∑ x, ∑ w,
      star (if w = z.2.1 0 then sign i x (z.1 0) else 0) * if w = z'.2.1 0 then sign i x (z'.1 0) else 0 :=
    sum_basis fun x w => star (if w = z.2.1 0 then sign i x (z.1 0) else 0) * if w = z'.2.1 0 then sign i x (z'.1 0) else 0
  rw [Fin.sum_univ_two, e, e, basis_eq]
  generalize z.1 0 = a, z'.1 0 = b, z.2.1 0 = u, z'.2.1 0 = u'
  by_cases h : u' = u
  · subst h; cases a <;> cases b <;> simp [sign, apply_ite star] <;> norm_num
  · simp [apply_ite star, h, Ne.symm h]
theorem shift_start (v : Bool → V) (z : (regs V).Basis) :
    shift (S := regs V) {0} v start z = if z.2.1 0 = v (z.1 0) then amp else 0 := by
  simp [shift, start, sub_eq_zero]
theorem mass_shift_start (v : Bool → V) : mass (shift (S := regs V) {0} v start) = 1 := by
  rw [mass_shift, mass_start]
theorem op_shift (o : Fin 2) (v : Bool → V) (z : (regs V).Basis) : (op o *ᵥ shift (S := regs V) {0} v start) z =
    ∑ x, if z.2.1 0 = v x then sign o (z.1 0) x * amp else 0 := by
  rw [funext (shift_start v)]
  refine (sum_basis fun x w => (if z.2.1 0 = w then sign o (z.1 0) x else 0) * if w = v x then amp else 0).trans ?_
  simp
theorem mass_plus (v : Bool → V) :
    mass (op 0 *ᵥ shift (S := regs V) {0} v start) = if v false = v true then 1 else 1 / 2 := by
  rw [funext (op_shift 0 v)]
  refine (sum_basis fun y w => ‖∑ x, if w = v x then sign 0 y x * amp else 0‖ ^ 2).trans ?_
  have e (w : V) : ‖∑ x, if w = v x then (1 / 2 : ℂ) * amp else 0‖ ^ 2 =
      (if w = v true then 1 / 8 else 0) + (if w = v false then 1 / 8 else 0) +
        if w = v true then (if v false = v true then 1 / 4 else 0) else 0 := by
    have h2 : ‖(1 / 2 : ℂ) * amp + 1 / 2 * amp‖ ^ 2 = 1 / 2 := by rw [← add_mul]; norm_num [amp_sq]
    have h1 : ‖(1 / 2 : ℂ) * amp‖ ^ 2 = 1 / 8 := by rw [norm_mul, mul_pow, amp_sq]; norm_num
    rw [Fintype.sum_bool]
    by_cases a : w = v true <;> by_cases b : w = v false
    · rw [if_pos a, if_pos b, if_pos a, if_pos b, if_pos a, if_pos (b.symm.trans a), h2]; norm_num
    · rw [if_pos a, if_neg b, if_pos a, if_neg b, if_pos a, if_neg (fun h => b (a.trans h.symm)), add_zero, h1]; norm_num
    · rw [if_neg a, if_pos b, if_neg a, if_pos b, if_neg a, zero_add, h1]; norm_num
    · rw [if_neg a, if_neg b, if_neg a, if_neg b, if_neg a]; norm_num
  simp only [sign, true_or, if_true, e]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, Fintype.sum_bool]
  split_ifs <;> norm_num
/-- The chance of the outcome 0. -/
theorem born_plus (v : Bool → V) : born (S := regs V) op (shift (S := regs V) {0} v start) 0 =
    .ofReal (if v false = v true then 1 else 1 / 2) := by
  rw [born_apply (S := regs V) keeps (mass_pos.1 (by rw [mass_shift_start]; exact one_pos)), mass_plus, mass_shift_start, div_one]
end Quantum.Range.Wit
