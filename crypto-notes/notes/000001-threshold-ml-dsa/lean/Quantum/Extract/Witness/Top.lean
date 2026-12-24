import Quantum.Extract.Witness.Cell
/-! # The witnesses and controls hold -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Wit
open Classical Common Matrix Finset
open scoped ENNReal
variable {Y : Type} [Fintype Y] [AddCommGroup Y] [Inhabited Y] {T α : Type}
theorem hc : ∀ x : Unit, x = () := fun _ => rfl
theorem npos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
theorem norm_root : ‖root Y‖ ^ 2 = 1 / Fintype.card Y := by
  rw [root, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), one_pow]
theorem settled_inl (y : Y) (g : Option Y → ℂ) : settled (.inl y) *ᵥ g = Pi.single (some y) (g (some y)) := by
  funext v; by_cases h : v = some y <;> simp [mulVec, dotProduct, settled, h]
theorem settled_inr (y : Y) (g : Option Y → ℂ) : settled (.inr y) *ᵥ g = Pi.single (some y) (root Y * g none) := by
  funext v; by_cases h : v = some y <;> simp [mulVec, dotProduct, settled, h, root]
theorem sum_single (v : Option Y) (a : ℂ) : ∑ u, ‖(Pi.single v a : Option Y → ℂ) u‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [sum_eq_single v] <;> simp +contextual
theorem run_split (mark : Unit → Y → T) (φ : α × Unit → ℝ≥0∞) (t : T) (k : Option Unit → Small Y T α) (L) (b : (one Y).Basis)
    {g : Option Y → ℂ} (g₀ g₁ : Option Y → ℂ) (h₀ : g₀ none = g none ∧ g₁ none = 0)
    (h : ∀ y, (mark () y = t → g₀ (some y) = 0 ∧ g₁ (some y) = g (some y)) ∧ (mark () y ≠ t → g₀ (some y) = g (some y) ∧ g₁ (some y) = 0)) :
    run mark φ (.ask (.extract t) k) L (vec () b g) = run mark φ (k none) L (vec () b g₀) + run mark φ (k (some ())) L (vec () b g₁) := by
  rw [run_extract hc, Fintype.sum_option, Fintype.sum_unique]
  congr 3 <;> funext v <;> rw [first_cell hc] <;> rcases v with _ | y
  · simp [h₀.1]
  · by_cases e : mark () y = t <;> simp [e, (h y).1, (h y).2]
  · simp [h₀.2]
  · by_cases e : mark () y = t <;> simp [e, (h y).1, (h y).2]
theorem run_value (φ : α × Unit → ℝ≥0∞) (y : Y) (k : Option Unit → Small Y Y α) (L) (b : (one Y).Basis) (g : Option Y → ℂ) :
    run (value Y) φ (.ask (.extract y) k) L (vec () b g) = run (value Y) φ (k none) L (vec () b (g - Pi.single (some y) (g (some y)))) +
      run (value Y) φ (k (some ())) L (vec () b (Pi.single (some y) (g (some y)))) :=
  run_split _ _ _ _ _ _ _ _ (by simp) fun u => ⟨fun e : u = y => by simp [e], fun e : u ≠ y => by simp [e]⟩
/-- A last classical query, whose answer decides the output. -/
theorem run_last (mark : Unit → Y → T) (φ : α × Unit → ℝ≥0∞) (out : Y → α) (b : (one Y).Basis) (g : Option Y → ℂ) :
    run mark φ (.ask (.hash ()) fun y => .ret (out y)) ∅ (vec () b g) =
      ∑ y, φ (out y, ()) * .ofReal (‖(swap *ᵥ g) (some y)‖ ^ 2 + ‖(swap *ᵥ g) none‖ ^ 2 / Fintype.card Y) := by
  rw [run_hash, Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [run_ret hc, run_ret hc, settled_inl, settled_inr, sum_single, sum_single, norm_mul, mul_pow, norm_root, Sum.elim_inl, Sum.elim_inr,
    id, ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2; ring
theorem rare : Rare (value Y) (1 / Fintype.card Y) := ⟨by positivity, fun _ τ => by
  rw [Textbook.pr, show {a : Y | value Y () a = τ} = {τ} from rfl, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  simp⟩
theorem opened_fits : Fits none' 0 0 0 1 1 (opened Y) := ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem opened_simulated : pr (· = some ()) (simulated (value Y) (opened Y) start) = 1 := by
  rw [pr_simulated _ opened_fits.1.unmark _ mass_start, empty_start, opened, run_hash, Fintype.sum_sum_type]
  have a (y : Y) : (swap *ᵥ Pi.single none 1) (some y) = root Y := by simp [swap, root]
  have b : ((swap (Y := Y)) *ᵥ Pi.single none 1) none = 0 := by simp [swap]
  simp only [settled_inl, settled_inr, a, b, run_value, run_ret hc, Textbook.ind, Sum.elim_inl, Sum.elim_inr, id, sum_single,
    Pi.single_eq_same, norm_root]
  simp [ENNReal.ofReal_inv_of_pos (npos (Y := Y)), ENNReal.mul_inv_cancel]
theorem opened_real : pr (· = some ()) (real (opened Y) start) = 0 := by
  rw [pr_real (value Y) opened_fits.1.unmark _ mass_start, empty_start]
  exact (congrArg ENNReal.toReal (run_last _ _ (fun _ => none) _ _)).trans (by simp [Textbook.ind])
theorem found_fits : Fits none' 0 1 1 0 1 (found Y) :=
  ⟨caps_reading fun _ => ⟨le_rfl, fun _ => trivial⟩, caps_reading fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem norm_stay : ‖(1 : ℂ) - 1 / Fintype.card Y‖ ^ 2 = (1 - 1 / Fintype.card Y) ^ 2 := by
  rw [show (1 : ℂ) - 1 / Fintype.card Y = ((1 - 1 / Fintype.card Y : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem read_eq (y : Y) : (fun v => swap v (some y) * root Y) = swap *ᵥ Pi.single (some y) (root Y) := by funext v; simp
theorem stay (y : Y) (x : ℂ) : (swap *ᵥ Pi.single (some y) x) (some y) = (1 - 1 / Fintype.card Y) * x := by simp [swap, mul_comm]
theorem found_simulated : pr (· = some ()) (simulated (value Y) (found Y) start) = (1 - 1 / Fintype.card Y) ^ 2 := by
  rw [pr_simulated _ found_fits.1.unmark _ mass_start, found, run_reading]
  simp only [read_eq, run_value, run_ret hc, Textbook.ind, stay, sum_single, norm_mul, mul_pow, norm_root, norm_stay, reduceCtorEq,
    if_false, zero_mul, zero_add, if_true, one_mul, sum_const, card_univ, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
  have := npos (Y := Y); field_simp
theorem checked_fits : Fits none' 0 1 1 1 1 (checked Y) :=
  ⟨caps_reading fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, caps_reading fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem checked_blind : Blind (checked Y) := fun _ => ⟨fun _ => rfl, fun _ => trivial⟩
theorem swap_swap (g : Option Y → ℂ) : swap *ᵥ (swap *ᵥ g) = g := by rw [mulVec_mulVec, swap_mul, one_mulVec]
theorem sum_off (y : Y) (w : Y → ℝ) (a : ℝ) (h : ∀ u, u ≠ y → w u = a) :
    ∑ u, Textbook.ind (fun r : Bool × Unit => r.1 = true) (decide (u ≠ y), ()) * ENNReal.ofReal (w u) = (Fintype.card Y - 1 : ℕ) * .ofReal a := by
  rw [← sum_erase _ (a := y) (by simp [Textbook.ind]), sum_congr rfl fun u hu => (by simp [Textbook.ind, (mem_erase.1 hu).1, h u (mem_erase.1 hu).1] :
    _ = ENNReal.ofReal a), sum_const, card_erase_of_mem (mem_univ y), card_univ, nsmul_eq_mul]
theorem checked_real : pr (· = true) (real (checked Y) start) = 0 := by
  rw [pr_real (value Y) checked_fits.1.unmark _ mass_start,
    show skip (checked Y) = (reading fun y => .ask (.hash ()) fun y' => .ret (decide (y' ≠ y)) : Small Y Y Bool) from rfl, run_reading]
  simp only [run_last, read_eq, swap_swap]
  rw [sum_eq_zero fun y _ => (sum_off y _ 0 fun u hu => by simp [hu]).trans (by simp), ENNReal.toReal_zero]
theorem checked_simulated : pr (· = true) (simulated (value Y) (checked Y) start) =
    4 * (Fintype.card Y - 1) ^ 3 / Fintype.card Y ^ 4 := by
  have N := npos (Y := Y)
  have nn : ‖(1 : ℂ) / Fintype.card Y‖ ^ 2 = (1 / Fintype.card Y) ^ 2 := by simp
  let a : ℝ := (1 / Fintype.card Y) ^ 2 * ((1 - 1 / Fintype.card Y) ^ 2 * (1 / Fintype.card Y)) +
    1 / Fintype.card Y * ((1 - 1 / Fintype.card Y) ^ 2 * (1 / Fintype.card Y)) / Fintype.card Y
  have off (y u : Y) (hu : u ≠ y) (x : ℂ) : (swap *ᵥ Pi.single (some y) x) (some u) = -(1 / Fintype.card Y * x) := by simp [swap, hu, mul_comm]
  have bot (y : Y) (x : ℂ) : (swap *ᵥ Pi.single (some y) x) none = root Y * x := by simp [swap, root, mul_comm]
  rw [pr_simulated _ checked_fits.1.unmark _ mass_start, checked, run_reading]
  simp only [read_eq, run_value, stay, run_last, mulVec_sub, swap_swap]
  rw [sum_congr rfl fun y _ => congrArg₂ (· + ·)
    (sum_off y _ a fun u hu => by
      simp only [Pi.sub_apply, off y u hu, bot, Pi.single_eq_of_ne (show some u ≠ some y by simpa), Pi.single_eq_of_ne (Option.some_ne_none y).symm,
        zero_sub, neg_neg, norm_neg, norm_mul, mul_pow, norm_root, norm_stay, nn, a])
    (sum_off y _ a fun u hu => by simp only [off y u hu, bot, norm_neg, norm_mul, mul_pow, norm_root, norm_stay, nn, a]),
    sum_const, card_univ, nsmul_eq_mul, ← two_mul]
  have c : ((Fintype.card Y - 1 : ℕ) : ℝ) = Fintype.card Y - 1 := by rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, c, ENNReal.toReal_ofReal (show 0 ≤ a by positivity), a]
  field_simp; ring
theorem lives : Lives := fun _ _ _ _ => ⟨mass_start, rare, ⟨opened_fits, opened_simulated⟩, ⟨found_fits, found_simulated⟩,
  checked_fits, checked_blind, checked_real, checked_simulated⟩
theorem needsBlind : NeedsBlind := fun h => by
  have := h.1
  rw [opened_real, opened_simulated] at this
  have r : √(1 * (1 / 128) : ℝ) < 1 / 8 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  norm_num at this r; linarith
theorem needsRare : NeedsRare := by
  have fits : Fits none' 0 0 0 1 1 (early (ZMod 2)) :=
    ⟨⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  refine ⟨fun h => ?_, fits, ?_⟩
  · have := h.2.2
    rw [checked_real, checked_simulated, show (1 * (1 / 4096) : ℝ) = (1 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (4 * ((Fintype.card (ZMod 2) : ℝ) - 1) ^ 3 / Fintype.card (ZMod 2) ^ 4) = (1 / 2) ^ 2 by simp; norm_num,
      Real.sqrt_sq (by norm_num)] at this
    norm_num at this
  · have c : (logged (early (ZMod 2)) [] []).Caps (fun _ => false) (Slot none' 0) 0 0 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    rw [pr_simulated _ c _ mass_start, empty_start,
      show logged (early (ZMod 2)) [] [] = .ask (.extract ()) fun x => .ask (.hash ()) fun y => .ret ((), [((), x)], [((), y)]) from rfl,
      run_split _ _ _ _ _ _ (Pi.single none 1) 0 (by simp) fun _ => by simp]
    have a (y : ZMod 2) : (swap *ᵥ Pi.single none 1) (some y) = root (ZMod 2) := by simp [swap, root]
    have b : ((swap (Y := ZMod 2)) *ᵥ Pi.single none 1) none = 0 := by simp [swap]
    simp only [run_last, a, b, norm_root, Textbook.ind, Missed]
    simp [ENNReal.toReal_mul]; norm_num
theorem witnesses : Lives ∧ NeedsBlind ∧ NeedsRare := ⟨lives, needsBlind, needsRare⟩
end Quantum.Extract.Wit
