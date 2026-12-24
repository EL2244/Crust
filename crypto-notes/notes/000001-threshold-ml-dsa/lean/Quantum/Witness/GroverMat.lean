import Quantum.Witness.Examples
/-! # The vectors and matrices of the two witnesses -/
noncomputable section
namespace Quantum.Wit
open Classical Common Matrix
variable {n : ℕ}

/-- The basis state with input x and answer y. -/
def at' (x : Fin n) (y : ZMod 2) : (one n).Basis := (fun _ => x, fun _ => y, ())
def pairs (n : ℕ) : Fin n × ZMod 2 ≃ (one n).Basis where
  toFun p := at' p.1 p.2
  invFun z := (z.1 0, z.2.1 0)
  left_inv _ := rfl
  right_inv z := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl) <;> rw [Subsingleton.elim i 0] <;> rfl
theorem bit (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
theorem sum_basis {M : Type} [AddCommMonoid M] (F : (one n).Basis → M) :
    ∑ z, F z = ∑ x : Fin n, (F (at' x 0) + F (at' x 1)) := by
  rw [← (pairs n).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Fin.sum_univ_two fun y : ZMod 2 => F (at' x y)
theorem each_basis (z : (one n).Basis) : ∃ x y, z = at' x y := ⟨_, _, ((pairs n).apply_symm_apply z).symm⟩
theorem at_fst (x x' : Fin n) (y y') : (at' x y).1 = (at' x' y').1 ↔ x = x' :=
  ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩
theorem at_snd (x x' : Fin n) (y y') : (at' x y).2 = (at' x' y').2 ↔ y = y' :=
  ⟨fun h => congrFun (congrArg Prod.fst h) 0, fun h => h ▸ rfl⟩
theorem one_at (x x' : Fin n) (y y') : (1 : Matrix (one n).Basis (one n).Basis ℂ) (at' x y) (at' x' y') =
    if x = x' ∧ y = y' then 1 else 0 := by
  rw [one_apply]
  exact if_congr ⟨fun h => ⟨congrFun (congrArg Prod.fst h) 0, congrFun (congrArg (·.2.1) h) 0⟩, fun h => h.1 ▸ h.2 ▸ rfl⟩ rfl rfl
theorem reflect_entry (i x x' : Fin 4) (y y') : reflect i (at' x y) (at' x' y') =
    if x = i ∧ y = y' then 1 / 2 - (if x = x' then 1 else 0) else 0 :=
  if_congr (and_congr Iff.rfl (at_snd ..)) (congrArg _ (if_congr (at_fst ..) rfl rfl)) rfl
theorem signs_entry (i x x' : Fin 2) (y y') : signs i (at' x y) (at' x' y') =
    if y = y' then (if i = 1 ∧ x ≠ x' then -1 / 2 else 1 / 2) else 0 :=
  if_congr (at_snd ..) (if_congr (and_congr Iff.rfl (not_congr (at_fst ..))) rfl rfl) rfl
/-- The vector after the layer. -/
def post (n : ℕ) (v : Fin n → ZMod 2) : (one n).Basis → ℂ := shift (S := one n) {0} v (first n)
/-- The sign that the value v x puts on the input x. -/
def sign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1
theorem shift_first (v : Fin n → ZMod 2) (x : Fin n) (y : ZMod 2) :
    post n v (at' x y) = (sign y * sign (v x) / √(2 * n) : ℝ) := by
  simp only [post, shift, first, at', Finset.mem_singleton, if_true]
  rcases bit y with rfl | rfl <;> rcases bit (v x) with h | h <;> simp [h, sign]
theorem sign_sq (b : ZMod 2) : sign b ^ 2 = 1 := by unfold sign; split <;> norm_num
theorem mass_shift_first (hn : 0 < n) (v : Fin n → ZMod 2) : mass (post n v) = 1 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [mass, sum_basis, shift_first, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, sign_sq]
  rw [Real.sq_sqrt (by positivity)]; simp; field_simp; norm_num
theorem mass_first (hn : 0 < n) : mass (first n) = 1 := by
  rw [← mass_shift_first hn fun _ => 0]; congr 1; funext z; simp [post, shift]
/-- The chance of the outcome i in Grover's step. -/
def weight (v : Fin 4 → ZMod 2) (i : Fin 4) : ℝ := ((∑ x, sign (v x)) / 2 - sign (v i)) ^ 2 / 4
theorem reflect_at (v : Fin 4 → ZMod 2) (i x : Fin 4) (y : ZMod 2) :
    (reflect i *ᵥ post 4 v) (at' x y) =
      ((if x = i then sign y * ((∑ x, sign (v x)) / 2 - sign (v i)) / √(2 * (4 : ℕ)) else 0 : ℝ) : ℂ) := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  simp only [mulVec, dotProduct, sum_basis, shift_first, reflect_entry]
  by_cases h : x = i
  · subst h
    rcases bit y with rfl | rfl <;> fin_cases x <;> simp [Fin.sum_univ_four, e, e.symm] <;> ring
  · simp [h]
theorem mass_reflect (v : Fin 4 → ZMod 2) (i : Fin 4) :
    mass (reflect i *ᵥ post 4 v) = weight v i := by
  simp only [mass, sum_basis, reflect_at, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_eq_single i (fun x _ h => by simp [h]) (by simp)]
  simp only [if_true, div_pow, mul_pow, sign_sq, weight]
  rw [Real.sq_sqrt (by positivity)]; push_cast; ring
theorem reflect_keeps : ∑ i, (reflect i)ᴴ * reflect i = 1 := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  ext z z'
  obtain ⟨x, y, rfl⟩ := each_basis z; obtain ⟨x', y', rfl⟩ := each_basis z'
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, sum_basis, reflect_entry, one_at]
  rcases bit y with rfl | rfl <;> rcases bit y' with rfl | rfl <;> fin_cases x <;> fin_cases x' <;>
    simp [Fin.sum_univ_four, e, e.symm, map_ofNat] <;> norm_num
theorem signs_keeps : ∑ i, (signs i)ᴴ * signs i = 1 := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  ext z z'
  obtain ⟨x, y, rfl⟩ := each_basis z; obtain ⟨x', y', rfl⟩ := each_basis z'
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, sum_basis, signs_entry, one_at]
  rcases bit y with rfl | rfl <;> rcases bit y' with rfl | rfl <;> fin_cases x <;> fin_cases x' <;>
    simp [Fin.sum_univ_two, e, e.symm, map_ofNat] <;> norm_num
theorem signs_at (v : Fin 2 → ZMod 2) (i x : Fin 2) (y : ZMod 2) :
    (signs i *ᵥ post 2 v) (at' x y) =
      ((sign y * (sign (v x) + (if i = 1 then -1 else 1) * sign (v (x + 1))) / 4 : ℝ) : ℂ) := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  have r : √(2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show (2 * ((2 : ℕ) : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [mulVec, dotProduct, sum_basis, shift_first, signs_entry, r]
  rcases bit y with rfl | rfl <;> fin_cases x <;> fin_cases i <;> simp [Fin.sum_univ_two, e, e.symm] <;> ring
theorem mass_signs (v : Fin 2 → ZMod 2) (i : Fin 2) : mass (signs i *ᵥ post 2 v) =
    if (if i = 1 then 1 else 0) = v 0 + v 1 then 1 else 0 := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  have e2 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [mass, sum_basis, signs_at, Complex.norm_real, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  rcases bit (v 0) with a | a <;> rcases bit (v 1) with b | b <;> fin_cases i <;>
    simp [show (1 : Fin 2) + 1 = 0 from rfl, a, b, sign, e, e.symm, e2] <;> norm_num
end Quantum.Wit
