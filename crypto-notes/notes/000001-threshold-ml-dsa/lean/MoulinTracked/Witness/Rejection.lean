import MoulinTracked.Statement.Table
/-! # The premises of the rejection theorem can be met at the real sizes

The ideal test, cut off at `θ = 9 B`, is fair for a shift of norm close to `B σ_x` that is spread over all 2,816
coordinates. An environment exists that uses an attempt. As a control, one changed weight gives another nonce. -/
noncomputable section
namespace MoulinTracked.Rejection.Witness
open Common Finset MeasureTheory MoulinTracked.Lines
open Moulin.Rejection (RealPair dot Test)
open scoped ENNReal
variable {Pub Sec : Type} {m : ℕ}

/-- The shift with all coordinates equal to `c`. -/
def level (c : ℝ) : RealPair := (fun _ => c, fun _ => c)
theorem dot_level (c : ℝ) : dot (level c) (level c) = 2816 * c ^ 2 := by
  simp only [dot, level, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
/-- The ideal test with public probability 1/2, cut off at `θ = 9 B`. -/
def clipped (N : Source Pub Sec m) (c B : ℝ) : Test Unit 1 :=
  ⟨fun _ => level c, fun _ _ => 1 / 2, fun _ _ x => 1 / 2 * Real.exp (min (theta N (level c) x) (9 * B))⟩
theorem fair (N : Source Pub Sec m) {c B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.063)
    (hc : 2816 * c ^ 2 ≤ (1.0000005 * B) ^ 2 * N.variance) : Fair N (clipped N c B) B := by
  have room : 1 / 2 * Real.exp (9 * B) ≤ 0.989 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 9 * B) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
    nlinarith
  refine ⟨fun _ => (dot_level c).trans_le hc, fun _ _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ => ?_,
    fun _ x => ?_, fun _ _ _ h => ?_, fun _ _ x _ h => ?_, fun _ _ x h _ => ?_, fun _ x h _ => ?_⟩ <;>
    simp only [clipped, Fin.sum_univ_one] at *
  · norm_num
  · norm_num
  · norm_num
  · exact room
  · positivity
  · linarith [Real.exp_le_exp.2 (min_le_right (theta N (level c) x) (9 * B))]
  · norm_num at h
  · rw [min_eq_left h, sub_self, abs_zero]; positivity
  · have := Real.exp_le_exp.2 (min_le_left (theta N (level c) x) (9 * B))
    have := Real.exp_pos (theta N (level c) x)
    nlinarith [show (0 : ℝ) < 1 / 2 ^ 41 by positivity]
  · rw [min_eq_right h.le]
    have := Real.exp_le_exp.2 h.le
    have : 0 ≤ 1 / 2 * Real.exp (9 * B) / 2 ^ 41 := by positivity
    linarith
theorem flat (N : Source Pub Sec m) {c B : ℝ} (h0 : 0 ≤ c) (h : c ≤ 7841) : Flat (clipped N c B) 7841 := by
  have : ENNReal.ofReal |c| ≤ 7841 := by
    rw [abs_of_nonneg h0, ← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal h
  exact fun _ => ⟨fun _ => this, fun _ => this⟩

/-- A test is fair and flat at the bound `B`, with a shift of norm at least `0.99 B σ_x`. -/
def Met (N : Source Pub Sec m) (B : ℝ) : Prop :=
  ∃ T : Test Unit 1, Fair N T B ∧ Flat T 7841 ∧ (0.99 * B) ^ 2 * N.variance ≤ dot (T.ν ()) (T.ν ())
theorem met18 : Met source18 0.0546 :=
  ⟨clipped _ 710 _, fair _ (by norm_num) (by norm_num) (by norm_num [source18]), flat _ (by norm_num) (by norm_num),
    le_of_le_of_eq (by norm_num [source18]) (dot_level 710).symm⟩
theorem met18large : Met source18 0.0627 :=
  ⟨clipped _ 812 _, fair _ (by norm_num) (by norm_num) (by norm_num [source18]), flat _ (by norm_num) (by norm_num),
    le_of_le_of_eq (by norm_num [source18]) (dot_level 812).symm⟩
theorem met35 : Met source35 0.0573 :=
  ⟨clipped _ 712 _, fair _ (by norm_num) (by norm_num) (by norm_num [source35]), flat _ (by norm_num) (by norm_num),
    le_of_le_of_eq (by norm_num [source35]) (dot_level 712).symm⟩
theorem metTable : Met Table.source 0.06273 :=
  ⟨clipped _ 812 _, fair _ (by norm_num) (by norm_num) (by norm_num [Table.source]), flat _ (by norm_num) (by norm_num),
    le_of_le_of_eq (by norm_num [Table.source]) (dot_level 812).symm⟩

/-- The strategy that uses attempt `t` of the one block at step `t`, while attempts are left. -/
abbrev walk (m : ℕ) (t : ℕ) (_ : View Unit Pub 1 1 t) : Move 1 m Unit :=
  if h : t < m then some (0, ⟨t, h⟩, ()) else none
theorem used_walk : ∀ t (h : View Unit Pub 1 1 t), used (walk m) t h = univ.filter fun p => p.2.val < t
  | 0, _ => by simp [used]
  | t + 1, h => by
    rw [used, used_walk t, walk]
    ext ⟨i, j⟩
    have := j.2
    split_ifs with ht
    · simp only [mem_insert, mem_filter, mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]; omega
    · simp only [mem_filter, mem_univ, true_and]; omega
/-- An environment exists that uses all attempts of a block, one after the other. -/
theorem environment [MeasurableSpace Pub] :
    ∃ Z : Environment Unit Pub Unit 1 m 1, ∀ h, used Z.σ m h = univ := by
  refine ⟨⟨.dirac (), inferInstance, walk m, fun t v => MeasurableSet.const ((if h : t < m then some (0, ⟨t, h⟩, ()) else none) = v),
    fun t h i j a e => ?_⟩, fun h => ?_⟩
  · rw [used_walk]
    unfold walk at e
    split_ifs at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    simp [← e.2.1]
  · exact (used_walk m h).trans (filter_true_of_mem fun p _ => p.2.2)

/-- A test that shifts nothing and never rejects, though its public probability is 1/2. It is not fair. -/
def always : Test Unit 1 := ⟨fun _ => 0, fun _ _ => 1 / 2, fun _ _ _ => 1⟩
/-- One attempt on the one block, and the event that it passes. -/
def once [MeasurableSpace Pub] (hm : 0 < m) : Environment Unit Pub Unit 1 m 1 :=
  ⟨.dirac (), inferInstance, fun t _ => if t = 0 then some (0, ⟨0, hm⟩, ()) else none, fun _ _ => .const _,
    fun t h i j a e => by
      split_ifs at e with h0
      subst h0; simp [used]⟩
def passed : Set (View Unit Pub 1 1 1) := {h | (h.2 0).1 = 1}
theorem chance_once [MeasurableSpace Pub] [MeasurableSingletonClass Pub] [Fintype Pub] [Fintype Sec] [Nonempty Pub] [Nonempty Sec] (hm : 0 < m)
    (N : Source Pub Sec m) (T : Test Unit 1) {c : ℝ} (hT : ∀ x, T.p () 0 x = c) :
    chance N (fun _ => T) (once hm) 1 passed = ENNReal.ofReal c := by
  have : IsProbabilityMeasure (noise N) := by unfold noise normal; infer_instance
  have hS : MeasurableSet (passed (Pub := Pub)) :=
    (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)) (measurableSet_singleton 1)
  have one (α β) : history N (fun _ => T) (once hm) α β 1 passed = ENNReal.ofReal c := by
    have next (h : View Unit Pub 1 1 0) :
        Measurable fun o : Moulin.Rejection.Shown 1 => ((h.1, Fin.snoc h.2 o) : View Unit Pub 1 1 1) :=
      measurable_const.prodMk (Measurable.of_eval fun i => by
        refine Fin.lastCases ?_ (fun j => j.elim0) i; simp only [Fin.snoc_last]; exact measurable_id)
    have pre (h : View Unit Pub 1 1 0) :
        (fun o : Moulin.Rejection.Shown 1 => ((h.1, Fin.snoc h.2 o) : View Unit Pub 1 1 1)) ⁻¹' passed = {o | o.1 = 1} := rfl
    have m1 : MeasurableSet {o : Moulin.Rejection.Shown 1 | o.1 = 1} := measurable_fst (measurableSet_singleton 1)
    have step (x) : attempt N T () x {o | o.1 = 1} = ENNReal.ofReal c := by
      simp only [attempt, Fin.sum_univ_one, hT, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [Measure.map_apply (by fun_prop) m1, Measure.dirac_apply' _ m1]
      simp
    have e0 : history N (fun _ => T) (once hm) α β 0 = .dirac (((), α), Fin.elim0) :=
      Measure.map_dirac' (by fun_prop) _
    rw [history, e0, Measure.dirac_bind (measurable_of_countable _), Measure.map_apply (next _) hS, pre]
    exact step _
  simp only [chance, one, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm, mul_div_assoc, ENNReal.div_self (by simp) (by finiteness), mul_one]
/-- Control: the bound at `2^60` attempts is false for the test that never rejects, so fairness cannot be dropped. -/
theorem unfair : ¬ chance source18 (fun _ => always) (once (by norm_num)) 1 passed ≤ 1040 / 1000 *
    chance source18 (fun _ => always.ideal) (once (by norm_num)) 1 passed ^ ((1680 - 1) / 1680 : ℝ) + 1 / 2 ^ 130 := by
  rw [chance_once (c := 1) _ _ _ fun _ => rfl, chance_once (c := 1 / 2) _ _ _ fun _ => rfl,
    ENNReal.ofReal_rpow_of_pos (by norm_num), not_le]
  have h : (1 / 2 : ℝ) ^ ((1680 - 1) / 1680 : ℝ) ≤ 3 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ _)).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]; norm_num
  calc _ ≤ ENNReal.ofReal (1040 / 1000) * ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 2 ^ 130) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (x := 1) (by norm_num),
          ENNReal.ofReal_pow (by norm_num)]
        simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
        gcongr
    _ < _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
        norm_num

/-- The profile `p18` with the weight of point 4 of the first lines raised from 8 to 10. -/
abbrev changed : Profile :=
  { p18 with runs := fun l => if l < 422512 then [(10, 1), (8, 79), (12, 2), (11, 8), (12, 1), (7, 2)] else p18.runs l }
/-- Control: the changed weight is read, and it changes the value of line 0 when all signs are 1. -/
theorem control : p18.weight 0 4 = 8 ∧ changed.weight 0 4 = 10 ∧
    Profile.value (P := p18) (fun _ _ => true) (fun _ => true, fun _ => true, fun _ => true, fun _ => true) 0 = 8800 ∧
    Profile.value (P := changed) (fun _ _ => true) (fun _ => true, fun _ => true, fun _ => true, fun _ => true) 0 = 8822 := by
  decide +kernel
end MoulinTracked.Rejection.Witness
