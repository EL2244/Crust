import Graupel.Generator.Blocks.Main
/-! The game on blocks can be won. A teller with no bound on its time asks for 16 blocks and tries all seeds. It always
accepts real blocks, and it accepts ideal blocks with a chance of at most one half. -/
noncomputable section
namespace Graupel.Generator.Blocks.Witness
open Common Classical Function
open scoped ENNReal

/-- The seed gives the block from its public values. -/
def Gives (K : GeneratorSeed) (y : Streams × PlainBlock) : Prop := y.2 = generate K y.1
/-- Some seed gives all 16 blocks. -/
def Fits (y : Fin 16 → Streams × PlainBlock) : Prop := ∃ K, ∀ n, Gives K (y n)
def search : Teller := (each 16 fun _ => call ()).bind fun y => .ret (decide (Fits y))

theorem fresh_search (p : PMF (Streams × PlainBlock)) : fresh (fun _ => p) search =
    (each 16 fun _ => p).map fun y => decide (Fits y) := by
  have one : fresh (A := fun _ : Unit => Streams × PlainBlock) (fun _ => p) (call ()) = p := PMF.bind_pure _
  rw [search, fresh_bind, fresh_each, one]; rfl

theorem real_wins : (game true).chance (fun _ => search) = 1 := by
  have all (K : GeneratorSeed) : fresh (fun _ => answer true K) search = PMF.pure true := by
    have e : answer true K = (unif Streams).map fun α => (α, generate K α) :=
      congrArg (PMF.bind _) (funext fun α => PMF.pure_map _ _)
    rw [fresh_search, e, each_pmf_map, PMF.map_comp]
    refine Eq.trans (congrArg (PMF.map · _) (funext fun α => ?_)) (PMF.map_const _ true)
    exact decide_eq_true (⟨K, fun _ => rfl⟩ : Fits fun n => (α n, generate K (α n)))
  rw [chance_game]; simp [all]

section
variable {α β : Type}
theorem map_eq_outer (p : PMF α) (f : α → β) (b : β) : p.map f b = p.toOuterMeasure {a | f a = b} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
theorem map_le_of_injective {p : PMF α} {f : α → β} (inj : Injective f) {c : ℝ≥0∞} (h : ∀ a, p a ≤ c) (b : β) :
    p.map f b ≤ c := by
  rw [map_eq_outer]
  by_cases e : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := e
    rw [show {a' | f a' = f a} = {a} from Set.ext fun _ => inj.eq_iff, PMF.toOuterMeasure_apply_singleton]; exact h a
  · rw [show {a' | f a' = b} = ∅ from Set.eq_empty_of_forall_notMem fun a ha => e ⟨a, ha⟩]; simp
theorem unif_map_card [Fintype α] [Nonempty α] (f : α → β) (v : β) [DecidablePred fun y => v = f y] :
    (unif α).map f v = (Finset.univ.filter fun y => v = f y).card * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [map_apply_fin, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : v = f y <;> simp [h]
end

/-- A quarter takes each value on at most 193 residues. -/
theorem quarter_mass (v : ℤ) : (unif (ZMod 769)).map quarter v ≤ 193 / 769 := by
  have few : (Finset.univ.filter fun y : ZMod 769 => v = quarter y).card ≤ 193 := by
    by_cases h : ∃ y, v = quarter y
    · obtain ⟨y, rfl⟩ := h
      have range : ∀ y : ZMod 769, ∃ c : Fin 4, quarter y = c.val := by decide +kernel
      have count : ∀ c : Fin 4, (Finset.univ.filter fun y : ZMod 769 => (c.val : ℤ) = quarter y).card ≤ 193 := by
        decide +kernel
      obtain ⟨c, hc⟩ := range y
      rw [hc]; exact count c
    · rw [Finset.filter_false_of_mem fun y _ e => h ⟨y, e⟩]; simp
  rw [unif_map_card, ZMod.card, div_eq_mul_inv]
  exact mul_le_mul' (by exact_mod_cast few) (by simp)

theorem each_le {α : Type} {n : ℕ} {p : Fin n → PMF α} {c : Fin n → ℝ≥0∞} (h : ∀ i a, p i a ≤ c i) (v : Fin n → α) :
    each n p v ≤ ∏ i, c i := by
  rw [each_apply]; exact Finset.prod_le_prod' fun i _ => h i (v i)

/-- No ideal block is likely, since it fixes 30,720 quarters. -/
theorem block_mass (b : PlainBlock) :
    ((unif Residues).map fun φ j t π => stepMaps π (φ j t π)) b ≤ (193 / 769 : ℝ≥0∞) ^ 30720 := by
  have law : ((unif Residues).map fun φ j t π => stepMaps π (φ j t π)) =
      (each 8 fun i => each 256 fun _ => each 60 fun _ => (unif (ZMod 769)).map (arcs i).at).map layout := by
    simp only [each_pmf_map, ← unif_pi, ← unif_residues, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun u => (layout_at u).symm)
  have q : arcsQuarter.at = quarter := funext arcsQuarter_at
  rw [law]
  refine map_le_of_injective layout_injective (fun u => ?_) b
  refine (each_le (c := fun i => ∏ _a : Fin 256, ∏ _r : Fin 60, if 6 ≤ i.val then 193 / 769 else 1)
    (fun i => each_le fun _ => each_le fun _ v => ?_) u).trans_eq ?_
  · split_ifs with six
    · have : arcs i = arcsQuarter := by fin_cases i <;> first | rfl | exact absurd six (by decide)
      rw [this, q]; exact quarter_mass v
    · exact PMF.coe_le_one _ _
  · generalize (193 / 769 : ℝ≥0∞) = x
    simp only [Fin.prod_univ_eight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [← pow_mul, ← pow_add]

/-- An ideal answer fits a given seed with a small chance. -/
theorem fits_mass (K : GeneratorSeed) :
    (answer false 0).map (fun y => decide (Gives K y)) true ≤ (193 / 769 : ℝ≥0∞) ^ 30720 := by
  simp only [answer, Bool.false_eq_true, if_false]
  have mass := block_mass
  generalize ((unif Residues).map fun φ j t π => stepMaps π (φ j t π)) = L at mass ⊢
  generalize (193 / 769 : ℝ≥0∞) ^ 30720 = c at mass ⊢
  rw [PMF.map_bind, PMF.bind_apply]
  refine (ENNReal.tsum_le_tsum (g := fun α => unif Streams α * c) fun α => mul_le_mul' le_rfl ?_).trans_eq ?_
  · rw [PMF.map_comp, map_eq_outer, show {b | ((fun y => decide (Gives K y)) ∘ (α, ·)) b = true} =
      {generate K α} from Set.ext fun _ => decide_eq_true_iff, PMF.toOuterMeasure_apply_singleton]
    exact mass _
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem ideal_loses : (game false).chance (fun _ => search) ≤ 1 / 2 := by
  have same (K : GeneratorSeed) : answer false K = answer false 0 := by
    simp only [answer, Bool.false_eq_true, if_false]
  have fits := fits_mass
  rw [chance_game]
  simp only [same, PMF.bind_const, fresh_search]
  generalize answer false 0 = p at fits ⊢
  have one (K : GeneratorSeed) : (each 16 fun _ => p).toOuterMeasure {y | ∀ n, Gives K (y n)} ≤
      ((193 / 769 : ℝ≥0∞) ^ 30720) ^ 16 := by
    have e := congrFun (congrArg DFunLike.coe (each_pmf_map (fun _ : Fin 16 => p)
      fun _ y => decide (Gives K y))) fun _ => true
    rw [map_eq_outer, each_apply] at e
    rw [show {y : Fin 16 → Streams × PlainBlock | ∀ n, Gives K (y n)} =
      {y | (fun n => decide (Gives K (y n))) = fun _ => true} from Set.ext fun _ => by simp [funext_iff], ← e]
    exact (Finset.prod_le_prod' fun _ _ => fits K).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have card : Fintype.card GeneratorSeed = (769 ^ 3) ^ 30720 := by
    rw [← Nat.card_eq_fintype_card]
    iterate 3 rw [Nat.card_fun]
    rw [card_field]
    iterate 4 rw [← pow_mul]
    congr 1; simp
  have small : (769 : ℝ≥0∞) ^ 3 * (193 / 769) ^ 16 ≤ 1 / 2 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp; norm_num
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
  rw [map_eq_outer, show {y | decide (Fits y) = true} = ⋃ K, {y | ∀ n, Gives K (y n)} from
    Set.ext fun _ => by rw [Set.mem_iUnion]; exact decide_eq_true_iff]
  refine (MeasureTheory.measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum one).trans ?_)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_mul (193 / 769 : ℝ≥0∞), mul_comm 30720, pow_mul (193 / 769 : ℝ≥0∞), ← mul_pow]
  refine (pow_le_pow_left' small _).trans ((pow_le_of_le_one zero_le (by simp) (by norm_num)).trans_eq ?_)
  rw [ENNReal.ofReal_div_of_pos two_pos]; simp

/-- The search wins, so the advantage is no empty notion, and the 60 terms on LWE cannot all be small for it. -/
theorem search_wins : 1 / 2 ≤ advantage search := by
  have := ideal_loses
  rw [advantage, real_wins]
  exact le_trans (by linarith) (le_abs_self _)
end Graupel.Generator.Blocks.Witness
