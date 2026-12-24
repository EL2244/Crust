import Quantum.Witness.HideVec
/-! # A regular Hadamard matrix of order 256, and the measurement in its rows -/
noncomputable section
namespace Quantum.Cross
open Classical Finset Matrix Quantum.Hiding.Wit

/-- The sign of a bit. -/
def sg (b : Bool) : ℝ := if b then -1 else 1
/-- The rows are orthogonal, and each row sums to 16. -/
structure Regular (B : Fin 256 → Fin 256 → Bool) : Prop where
  dot : ∀ y y', ∑ x, sg (B y x) * sg (B y' x) = if y = y' then 256 else 0
  row : ∀ y, ∑ x, sg (B y x) = 16
/-- One factor, the matrix J - 2 I of order 4. -/
def four (a b : Fin 4) : ℤ := if a = b then -1 else 1
theorem four_dot : ∀ a a' : Fin 4, ∑ b, four a b * four a' b = if a = a' then 4 else 0 := by decide
theorem four_row : ∀ a : Fin 4, ∑ b, four a b = 2 := by decide
theorem four_sq (a b : Fin 4) : four a b = 1 ∨ four a b = -1 := by unfold four; split_ifs <;> simp
def entry (y x : Fin 4 → Fin 4) : ℤ := ∏ i, four (y i) (x i)
theorem entry_sq (y x : Fin 4 → Fin 4) : entry y x = 1 ∨ entry y x = -1 := by
  unfold entry
  refine prod_induction _ (fun z : ℤ => z = 1 ∨ z = -1) ?_ (.inl rfl) fun i _ => four_sq _ _
  rintro a b (rfl | rfl) (rfl | rfl) <;> simp
theorem sum_pi (F : Fin 4 → Fin 4 → ℤ) : ∑ x : Fin 4 → Fin 4, ∏ i, F i (x i) = ∏ i, ∑ b, F i b := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
theorem entry_dot (y y' : Fin 4 → Fin 4) : ∑ x, entry y x * entry y' x = if y = y' then 256 else 0 := by
  simp only [entry, ← prod_mul_distrib]
  rw [sum_pi fun i b => four (y i) b * four (y' i) b]
  simp only [four_dot]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (if_neg hi)
theorem entry_row (y : Fin 4 → Fin 4) : ∑ x, entry y x = 16 := by
  unfold entry
  rw [sum_pi fun i b => four (y i) b]
  simp [four_row]
theorem exists_regular : ∃ B, Regular B := by
  let e : Fin 256 ≃ (Fin 4 → Fin 4) := (finFunctionFinEquiv (m := 4) (n := 4)).symm
  have s (y x) : sg (decide (entry y x = -1)) = (entry y x : ℝ) := by
    rcases entry_sq y x with h | h <;> simp [sg, h]
  refine ⟨fun y x => decide (entry (e y) (e x) = -1), fun y y' => ?_, fun y => ?_⟩
  · simp only [s]
    rw [e.sum_comp fun x => (entry (e y) x : ℝ) * entry (e y') x]
    have := congrArg (Int.cast : ℤ → ℝ) (entry_dot (e y) (e y'))
    push_cast at this
    simpa using this
  · simp only [s]
    rw [e.sum_comp fun x => (entry (e y) x : ℝ)]
    exact_mod_cast entry_row (e y)

variable {B : Fin 256 → Fin 256 → Bool}
/-- The places of a row with the sign -1. -/
def block (B : Fin 256 → Fin 256 → Bool) (y : Fin 256) : Finset (Fin 256) := univ.filter fun x => B y x
theorem card_block (h : Regular B) (y) : (block B y).card = 120 := by
  have e : ∑ x, sg (B y x) = ∑ x : Fin 256, (1 - 2 * if B y x then (1 : ℝ) else 0) :=
    sum_congr rfl fun x _ => by cases B y x <;> norm_num [sg]
  have := h.row y
  rw [e, sum_sub_distrib, ← mul_sum, sum_boole] at this
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  have c : ((block B y).card : ℝ) = 120 := by unfold block; push_cast at this; linarith
  exact_mod_cast c
/-- A row as a vector of norm 1. -/
def row (B : Fin 256 → Fin 256 → Bool) (y : Fin 256) : (regs 256).Basis → ℂ := vec fun x => sg (B y x) / 16
theorem dot_row (h : Regular B) (y y') : star (row B y) ⬝ᵥ row B y' = if y = y' then 1 else 0 := by
  rw [row, row, dot_vec]
  have : ∑ x, sg (B y x) / 16 * (sg (B y' x) / 16) = (∑ x, sg (B y x) * sg (B y' x)) / 256 := by
    rw [sum_div]; exact sum_congr rfl fun x _ => by ring
  rw [this, h.dot]; split_ifs <;> simp
theorem mass_row (h : Regular B) (y) : mass (row B y) = 1 := by
  have := (mass_eq_dot (row B y)).trans (dot_row h y y)
  simpa using this
theorem proj_mul (h : Regular B) (y y') : proj (row B y) * proj (row B y') = if y = y' then proj (row B y) else 0 := by
  rw [proj, proj, vecMulVec_mul_vecMulVec, dot_row h]
  split_ifs with e
  · subst e; rw [one_smul]
  · simp
/-- Outcome y + 1 projects on row y, and outcome 0 on the rest. -/
def rows (B : Fin 256 → Fin 256 → Bool) : Fin (256 + 1) → Matrix (regs 256).Basis (regs 256).Basis ℂ :=
  Fin.cons (1 - ∑ y, proj (row B y)) fun y => proj (row B y)
theorem rows_keep (h : Regular B) : ∑ i, (rows B i)ᴴ * rows B i = 1 := by
  have sq : (∑ y, proj (row B y)) * ∑ y, proj (row B y) = ∑ y, proj (row B y) := by
    rw [sum_mul_sum]; simp only [proj_mul h, sum_ite_eq, mem_univ, if_true]
  rw [Fin.sum_univ_succ]
  simp only [rows, Fin.cons_zero, Fin.cons_succ, conjTranspose_sub, conjTranspose_one, conjTranspose_sum, proj_herm,
    proj_mul h, if_true, sub_mul, mul_sub, one_mul, mul_one, sq]
  abel
/-- After a phase call that marks k, a row with the sign -1 at k has the weight (18/256)^2. -/
theorem mass_marked (h : Regular B) {y k : Fin 256} (hk : B y k) :
    mass (proj (row B y) *ᵥ vec fun x => if decide (x = k) then -flat 256 x else flat 256 x) = (18 / 256) ^ 2 := by
  have r : √(256 : ℝ) = 16 := by rw [show (256 : ℝ) = 16 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have e (x) : sg (B y x) / 16 * (if decide (x = k) then -flat 256 x else flat 256 x) =
      sg (B y x) / 256 + if x = k then 2 / 256 else 0 := by
    by_cases hx : x = k
    · subst hx; simp [flat, r, sg, hk]; norm_num
    · simp [flat, r, hx]; ring
  rw [proj_mulVec, mass_smul, mass_row h, mul_one, row, dot_vec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [e]
  rw [sum_add_distrib, ← sum_div, h.row, sum_ite_eq']
  norm_num
end Quantum.Cross
