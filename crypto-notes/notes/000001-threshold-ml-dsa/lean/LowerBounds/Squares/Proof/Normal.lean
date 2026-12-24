import LowerBounds.Squares.Statement.Normal
import LowerBounds.Squares.Proof.Attempts

/-!
# Proof for simulators that show normal responses

Two test functions. One guesses nonce plus shift among the candidates. The other shows that the responses are not much
shorter than normal ones.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory InformationTheory Classical Data
open scoped ENNReal NNReal

variable {J n Run A View : Type} [Fintype J] [Fintype n] [Fintype Run] [Fintype A] [MeasurableSpace A]
  [DiscreteMeasurableSpace A] [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]

/-- The logarithm of the mean density over the candidates. -/
def guess (Y : A → Finset (n → ℝ)) (β : A → n → ℝ≥0) (T : n → ℝ≥0) (M : ℕ) (p : A × (n → ℝ)) : ℝ :=
  Real.log ((∑ x ∈ Y p.1, Real.exp (ellN x (β p.1) T p.2)) / M)

variable {Y : A → Finset (n → ℝ)} {β : A → n → ℝ≥0} {T : n → ℝ≥0} {M : ℕ}

lemma measurable_guess : Measurable (guess Y β T M) :=
  measurable_from_prod_countable_right fun s => by simp only [guess]; fun_prop

lemma le_guess (hM : ∀ s, (Y s).card ≤ M) {s : A} {x : n → ℝ} (hx : x ∈ Y s) (z : n → ℝ) :
    ellN x (β s) T z - Real.log M ≤ guess Y β T M (s, z) ∧ guess Y β T M (s, z) ≤ ∑ x ∈ Y s, |ellN x (β s) T z| := by
  have h1 := Finset.single_le_sum (f := fun x => Real.exp (ellN x (β s) T z)) (fun x _ => (Real.exp_pos _).le) hx
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast (Finset.card_pos.mpr ⟨_, hx⟩).trans_le (hM s)
  have h3 := div_pos ((Real.exp_pos _).trans_le h1) (show (0 : ℝ) < M by linarith)
  constructor
  · rw [guess, Real.le_log_iff_exp_le h3, Real.exp_sub, Real.exp_log (by linarith)]
    gcongr
  · rw [guess, Real.log_le_iff_le_exp h3, div_le_iff₀ (by linarith)]
    calc _ ≤ ∑ _x ∈ Y s, Real.exp (∑ x ∈ Y s, |ellN x (β s) T z|) :=
          Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ((le_abs_self _).trans
            (Finset.single_le_sum (f := fun x => |ellN x (β s) T z|) (fun _ _ => abs_nonneg _) hx))
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          gcongr
          exact hM _

lemma lintegral_exp_guess (hM : ∀ s, (Y s).card ≤ M) (hβ : ∀ s i, 0 < β s i) (hT : ∀ i, 0 < T i) (s : A) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (guess Y β T M (s, z))) ∂normal T ≤ 1 := by
  rcases (Y s).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · simp [guess, h0]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Finset.card_pos.mpr ⟨_, hx0⟩).trans_le (hM s)
  have e1 : ∀ z, ENNReal.ofReal (Real.exp (guess Y β T M (s, z))) =
      (∑ x ∈ Y s, ENNReal.ofReal (Real.exp (0 + ellN x (β s) T z))) * ENNReal.ofReal (1 / M) := fun z => by
    rw [guess, Real.exp_log (div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨x0, hx0⟩) (by linarith)),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le), mul_one_div]
    simp
  simp_rw [e1]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_finsetSum _ fun x _ => by fun_prop]
  simp only [lintegral_exp_add_ellN _ _ (hβ s) hT, Real.exp_zero, ENNReal.ofReal_one, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_one, mul_one_div,
    div_le_one (by linarith)]
  exact_mod_cast hM s

/-- The variances with `b` on passes and `c` elsewhere. -/
def onPass (b c : n → ℝ≥0) (Λ : J → Bool) (p : J × n) : ℝ≥0 := if Λ p.1 then b p.2 else c p.2

/-- The outcomes of all attempts, read as a set of passes with responses. -/
lemma lintegral_outcomes (b c : n → ℝ≥0) (q : J → ℝ) (m : J → n → ℝ) (s : View)
    {φ : (View × (J → Bool)) × (J × n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (inv : ∀ l z, φ (l, mask l.2 z) = φ (l, z)) :
    ∫⁻ o, φ (read o) ∂(Measure.pi fun j => outcome b (q j) (m j)).map (Prod.mk s) =
      ∑ Λ : J → Bool, (∏ j, ENNReal.ofReal (if Λ j then q j else 1 - q j)) *
        ∫⁻ z, φ ((s, Λ), z) ∂normalAt (Function.uncurry (keep Λ m)) (onPass b c Λ) := by
  have m0 : Measurable fun o : View × (J → Bool × (n → ℝ)) => φ (read o) := by fun_prop
  set out : J → Bool → (n → ℝ) → Bool × (n → ℝ) := fun j t g => (t, if t then m j + g else 0) with hout
  have om : ∀ j t, Measurable (out j t) := fun j t => by simp only [hout]; split_ifs <;> fun_prop
  have e : (fun j => outcome b (q j) (m j)) = fun j =>
      ENNReal.ofReal (if true then q j else 1 - q j) • (normal b).map (out j true) +
        ENNReal.ofReal (if false then q j else 1 - q j) • (normal b).map (out j false) := by
    funext j; simp [outcome, hout]
  have fin : ∀ j t, IsFiniteMeasure (ENNReal.ofReal (if t = true then q j else 1 - q j) • (normal b).map (out j t)) :=
    fun j t => Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [lintegral_map m0 (by fun_prop), e,
    pi_add_eq_sum fun j t => ENNReal.ofReal (if t = true then q j else 1 - q j) • (normal b).map (out j t),
    lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun Λ _ => ?_
  rw [pi_smul' _ (fun j => ENNReal.ofReal_ne_top), lintegral_smul_measure,
    ← Measure.pi_map_pi fun j => (om j (Λ j)).aemeasurable, lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul,
    ← normal_map_add, lintegral_map (by fun_prop) (by fun_prop)]
  congr 1
  have e2 : onPass b c Λ = Function.uncurry fun j => if Λ j then b else c := by
    funext p; by_cases hp : Λ p.1 <;> simp [onPass, Function.uncurry, hp]
  have m1 : Measurable fun g : J → n → ℝ => φ ((s, Λ), Function.uncurry (keep Λ (m + g))) := by fun_prop
  have e3 : ∀ g : J → n → ℝ, keep Λ (m + keep Λ g) = keep Λ (m + g) := fun g => by
    funext j; simp only [keep, Pi.add_apply]; split_ifs <;> rfl
  have e4 := lintegral_pi_keep Λ (fun _ => normal b) (fun j => normal (if Λ j then b else c))
    (fun j hj => by rw [if_pos hj]) (fun j _ => measure_univ) m1
  simp only [e3, measure_univ, ite_self, Finset.prod_const_one, one_mul] at e4
  refine e4.trans ?_
  rw [e2, ← normal_flat, lintegral_map (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun g => ?_
  rw [← inv (s, Λ) (_ + _)]
  congr 2
  funext p
  simp only [mask, Function.uncurry, keep, Pi.add_apply]
  split_ifs <;> rfl

lemma ellN_mask {b c : n → ℝ≥0} (Λ : J → Bool) {y : J × n → ℝ} (hy : ∀ p, ¬ Λ p.1 → y p = 0) (z : J × n → ℝ) :
    ellN y (onPass b c Λ) (fun p => c p.2) (mask Λ z) = ellN y (onPass b c Λ) (fun p => c p.2) z :=
  Finset.sum_congr rfl fun p _ => by by_cases hp : Λ p.1 <;> simp [ell, mask, onPass, hp, hy]

/-- Sets the responses of failed attempts to zero. -/
def mk (p : (View × (J → Bool)) × (J × n → ℝ)) : (View × (J → Bool)) × (J × n → ℝ) := (p.1, mask p.1.2 p.2)

@[fun_prop] lemma measurable_mk : Measurable (mk : (View × (J → Bool)) × (J × n → ℝ) → _) :=
  measurable_from_prod_countable_right fun l =>
    measurable_const.prodMk (Measurable.of_eval fun p => by simp only [mask]; split_ifs <;> fun_prop)

lemma mk_mask (l : View × (J → Bool)) (z : J × n → ℝ) : mk (l, mask l.2 z) = mk (l, z) := by
  simp only [mk, Prod.mk.injEq, true_and]; funext p; by_cases hp : l.2 p.1 <;> simp [mask, hp]

variable [MeasurableSpace Run] [DiscreteMeasurableSpace Run] (P : Measure Run) [IsProbabilityMeasure P]
  (shown : Run → View) (q : Run → J → ℝ) (m : Run → J → n → ℝ) (b c : n → ℝ≥0)

/-- The chance of a run and a set of passes. -/
def wt (r : Run × (J → Bool)) : ℝ := P.real {r.1} * ∏ j, if r.2 j then q r.1 j else 1 - q r.1 j
/-- The centres of the passes. -/
def ctr (r : Run × (J → Bool)) : J × n → ℝ := Function.uncurry (keep r.2 (m r.1))
/-- The real view, with normal values filled in at failed attempts. -/
def filled : Measure ((View × (J → Bool)) × (J × n → ℝ)) := ∑ r : Run × (J → Bool),
  ENNReal.ofReal (wt P q r) • (normalAt (ctr m r) (onPass b c r.2)).map (Prod.mk (shown r.1, r.2))

lemma ctr_idle (r : Run × (J → Bool)) (p : J × n) (hp : ¬ r.2 p.1) : ctr m r p = 0 := by
  simp [ctr, keep, Function.uncurry, hp]

lemma sum_wt : ∑ r, wt P q r = 1 := by
  simp only [wt, Fintype.sum_prod_type, ← Finset.mul_sum,
    fun r => sum_pattern fun j (t : Bool) => if t then q r j else 1 - q r j]
  simp

lemma normalView_map (ω : Measure (View × (J → Bool))) [IsProbabilityMeasure ω] :
    (normalView ω c).map (mk ∘ read) = (ω.prod (normal fun p : J × n => c p.2)).map mk := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have m1 : Measurable fun p => φ (mk p) := by fun_prop
  have m2 : Measurable fun o : View × (J → Bool × (n → ℝ)) => φ (mk (read o)) := by fun_prop
  rw [lintegral_map hφ (by fun_prop), lintegral_map hφ measurable_mk, lintegral_prod _ m1.aemeasurable]
  change ∫⁻ o, φ (mk (read o)) ∂_ = _
  rw [normalView, Measure.lintegral_bind Measurable.of_discrete.aemeasurable m2.aemeasurable]
  refine lintegral_congr fun l => ?_
  rw [lintegral_outcomes c c _ (fun _ => 0) l.1 m1 fun l z => by rw [mk_mask], Finset.sum_eq_single l.2]
  · have a1 : (∏ j, ENNReal.ofReal (if l.2 j then (if l.2 j then 1 else 0) else 1 - if l.2 j then 1 else 0)) = 1 :=
      Finset.prod_eq_one fun j _ => by split_ifs <;> simp
    have a2 : Function.uncurry (keep l.2 (fun _ => 0 : J → n → ℝ)) = fun _ => 0 := by
      funext p; simp [keep, Function.uncurry]
    have a3 : onPass c c l.2 = fun p : J × n => c p.2 := by funext p; simp [onPass]
    rw [a1, a2, a3, one_mul]; rfl
  · intro Λ _ hΛ
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hΛ
    rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
    cases h1 : Λ j <;> cases h2 : l.2 j <;> simp_all
  · simp

variable {q} (q0 : ∀ r j, 0 ≤ q r j) (q1 : ∀ r j, q r j ≤ 1)
include q0 q1

lemma factor_nonneg (r j) (t : Bool) : 0 ≤ if t then q r j else 1 - q r j := by
  split_ifs; exacts [q0 r j, sub_nonneg.mpr (q1 r j)]

lemma wt_nonneg (r) : 0 ≤ wt P q r :=
  mul_nonneg measureReal_nonneg (Finset.prod_nonneg fun _ _ => factor_nonneg q0 q1 _ _ _)

lemma realView_map : (realView P shown q m b).map (mk ∘ read) = (filled P shown q m b c).map mk := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have m1 : Measurable fun p => φ (mk p) := by fun_prop
  have m2 : Measurable fun o : View × (J → Bool × (n → ℝ)) => φ (mk (read o)) := by fun_prop
  rw [lintegral_map hφ (by fun_prop), lintegral_map hφ measurable_mk]
  change ∫⁻ o, φ (mk (read o)) ∂_ = _
  rw [realView, Measure.lintegral_bind Measurable.of_discrete.aemeasurable m2.aemeasurable, lintegral_fintype, filled,
    lintegral_finsetSum_measure, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lintegral_outcomes b c (q r) (m r) (shown r) m1 fun l z => by rw [mk_mask], Finset.sum_mul]
  refine Finset.sum_congr rfl fun Λ _ => ?_
  rw [lintegral_smul_measure, lintegral_map m1 (by fun_prop), smul_eq_mul, wt, ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal, ENNReal.ofReal_prod_of_nonneg fun j _ => factor_nonneg q0 q1 _ _ _, mul_comm (P {r}),
    mul_right_comm]
  rfl

lemma test_filled (ω : Measure (View × (J → Bool))) [IsProbabilityMeasure ω] {L : ℝ} (hL : 0 ≤ L)
    (loss : klDiv (realView P shown q m b) (normalView ω c) ≤ ENNReal.ofReal L)
    {ψ : (View × (J → Bool)) × (J × n → ℝ) → ℝ} (ψm : Measurable ψ) (inv : ∀ p, ψ (mk p) = ψ p)
    (ψi : ∀ r : Run × (J → Bool), Integrable (fun z => ψ ((shown r.1, r.2), z)) (normalAt (ctr m r) (onPass b c r.2)))
    (one : ∀ l, ∫⁻ z, ENNReal.ofReal (Real.exp (ψ (l, z))) ∂normal (fun p : J × n => c p.2) ≤ 1) :
    ∑ r, wt P q r * ∫ z, ψ ((shown r.1, r.2), z) ∂normalAt (ctr m r) (onPass b c r.2) ≤ L := by
  have w0 := wt_nonneg P q0 q1
  have mkm := measurable_mk (View := View) (J := J) (n := n)
  have rd : Measurable (mk ∘ read : View × (J → Bool × (n → ℝ)) → _) := by fun_prop
  have e1 := realView_map P shown m b c q0 q1
  have e2 := normalView_map c ω
  have pμ : IsProbabilityMeasure (filled P shown q m b c) := ⟨by
    simp only [filled, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => w0 r, sum_wt, ENNReal.ofReal_one]⟩
  have p1 : IsProbabilityMeasure ((filled P shown q m b c).map mk) := (Measure.isProbabilityMeasure_map_iff mkm.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((ω.prod (normal fun p : J × n => c p.2)).map mk) :=
    (Measure.isProbabilityMeasure_map_iff mkm.aemeasurable).2 inferInstance
  have f1 : IsFiniteMeasure (realView P shown q m b) := ⟨by
    rw [← Set.preimage_univ (f := mk ∘ read), ← Measure.map_apply rd MeasurableSet.univ, e1]
    exact measure_lt_top _ _⟩
  have f2 : IsFiniteMeasure (normalView ω c) := ⟨by
    rw [← Set.preimage_univ (f := mk ∘ read), ← Measure.map_apply rd MeasurableSet.univ, e2]
    exact measure_lt_top _ _⟩
  have dpi := (klDiv_map_le (realView P shown q m b) (normalView ω c) rd).trans loss
  rw [e1, e2] at dpi
  have i1 : ∀ r : Run × (J → Bool), Integrable ψ
      (ENNReal.ofReal (wt P q r) • (normalAt (ctr m r) (onPass b c r.2)).map (Prod.mk (shown r.1, r.2))) := fun r =>
    ((integrable_map_measure ψm.aestronglyMeasurable (by fun_prop)).mpr (ψi r)).smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable ψ (filled P shown q m b c) := integrable_finsetSum_measure.mpr fun r _ => i1 r
  have e : ψ ∘ mk = ψ := funext inv
  have i3 : Integrable ψ ((filled P shown q m b c).map mk) := by
    rw [integrable_map_measure ψm.aestronglyMeasurable mkm.aemeasurable, e]; exact i2
  have i4 : ∫⁻ x, ENNReal.ofReal (Real.exp (ψ x)) ∂(ω.prod (normal fun p : J × n => c p.2)).map mk ≤
      ENNReal.ofReal 1 := by
    rw [lintegral_map (by fun_prop) mkm, ENNReal.ofReal_one]
    simp only [inv]
    rw [lintegral_prod _ (by fun_prop)]
    exact (lintegral_mono one).trans (by simp)
  have key := (test_le_klDiv _ _ ψm i3 zero_le_one i4).trans dpi
  rw [ENNReal.ofReal_le_ofReal_iff hL, probReal_univ, add_sub_cancel_right,
    integral_map mkm.aemeasurable ψm.aestronglyMeasurable] at key
  simp only [inv] at key
  rw [filled, integral_finsetSum_measure fun r _ => i1 r] at key
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_)) key
  rw [integral_smul_measure, integral_map (by fun_prop) ψm.aestronglyMeasurable, ENNReal.toReal_ofReal (w0 r),
    smul_eq_mul]

omit q0 q1 in
lemma two_tests {t : ℝ≥0} (ht : 0 < t) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (r : Run × (J → Bool)) :
    (∑ j, if r.2 j then ∑ i, Real.log (c i / b i) / 2 - Fintype.card n * t / 4 else 0) ≤
      ∫ z, ellN (ctr m r) (onPass b c r.2) (fun p => c p.2) z ∂normalAt (ctr m r) (onPass b c r.2) +
      (∫ z, ellN 0 (onPass (fun i => c i / (1 + t)) c r.2) (fun p => c p.2) z
        ∂normalAt (ctr m r) (onPass b c r.2)) / t := by
  have ht' : (0 : ℝ) < t := ht
  rw [integral_ellN, integral_ellN, Finset.sum_div, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : r.2 j
  · have e0 : (Fintype.card n : ℝ) * t / 4 = ∑ _i : n, (t : ℝ) / 4 := by simp; ring
    rw [if_pos hj, e0, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (0 : ℝ) < b i := hb i
    have h2 : (0 : ℝ) < c i := hc i
    have e4 : (c i : ℝ) / (c i / (1 + t)) = 1 + t := by field_simp
    have g1 := Real.le_log_one_add_of_nonneg ht'.le
    simp only [onPass, hj, if_true, Pi.zero_apply, sub_self, sub_zero]
    push_cast
    generalize ctr m r (j, i) = y
    have e5 : (Real.log (1 + t) / 2 - (b i + y ^ 2) / (2 * (c i / (1 + t))) + (b i + y ^ 2) / (2 * c i)) / t =
        Real.log (1 + t) / (2 * t) - (b i + y ^ 2) / (2 * c i) := by field_simp; ring
    have e6 : ((b i : ℝ) + 0 ^ 2) / (2 * b i) = 1 / 2 := by field_simp; ring
    have g2 : 1 / 2 - t / 4 ≤ Real.log (1 + t) / (2 * t) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ g1
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_pos (mul_pos ht' ht') ht']
    rw [e4, e5, e6]
    linarith
  · rw [if_neg hj]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_).symm
    have h2 : (c i : ℝ) ≠ 0 := (show (0 : ℝ) < c i from hc i).ne'
    simp [onPass, hj, ctr_idle m r (j, i) hj, h2]

theorem normal_general {M : ℕ} {L : ℝ} {t : ℝ≥0} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (hL : 0 ≤ L) (ht : 0 < t)
    (hM : FewNonces shown m M) (ω : Measure (View × (J → Bool))) [IsProbabilityMeasure ω]
    (loss : klDiv (realView P shown q m b) (normalView ω c) ≤ ENNReal.ofReal L) :
    (∑ j, ∫ r, q r j ∂P) * (∑ i, Real.log (c i / b i) / 2) - (∑ j, ∫ r, q r j ∂P) * Fintype.card n * t / 4 -
      L * (1 + 1 / t) ≤ Real.log M := by
  have w0 := wt_nonneg P q0 q1
  have hop : ∀ (β : n → ℝ≥0), (∀ i, 0 < β i) → ∀ (Λ : J → Bool) p, 0 < onPass β c Λ p := fun β hβ Λ p => by
    unfold onPass; split_ifs; exacts [hβ _, hc _]
  let Y : View × (J → Bool) → Finset (J × n → ℝ) :=
    fun l => (Finset.univ.filter fun r => shown r = l.1).image fun r => ctr m (r, l.2)
  have hYM : ∀ l, (Y l).card ≤ M := fun l => by
    refine le_trans ?_ (card_le_of_fewNonces hM l.1)
    refine le_trans (Finset.card_le_card fun y hy => ?_)
      (Finset.card_image_le (f := fun x => Function.uncurry (keep l.2 x)))
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨r, hr, rfl⟩, rfl⟩
  have mem : ∀ r : Run × (J → Bool), ctr m r ∈ Y (shown r.1, r.2) := fun r =>
    Finset.mem_image.mpr ⟨r.1, by simp, rfl⟩
  have idle : ∀ l, ∀ x ∈ Y l, ∀ p, ¬ l.2 p.1 → x p = 0 := fun l x hx => by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    exact ctr_idle m (r, l.2)
  clear_value Y
  have lg := fun (r : Run × (J → Bool)) z =>
    le_guess (β := fun l => onPass b c l.2) (T := fun p => c p.2) hYM (mem r) z
  simp only at lg
  have i1 : ∀ (r : Run × (J → Bool)) x, Integrable (fun z => ellN x (onPass b c r.2) (fun p => c p.2) z)
      (normalAt (ctr m r) (onPass b c r.2)) := fun r x => integrable_ellN _ _ _ _ _
  have i2 : ∀ r : Run × (J → Bool), Integrable (fun z => ellN (ctr m r) (onPass b c r.2) (fun p => c p.2) z -
      Real.log M) (normalAt (ctr m r) (onPass b c r.2)) := fun r => (i1 r _).sub (integrable_const _)
  have gi : ∀ r : Run × (J → Bool), Integrable (fun z => guess Y (fun l => onPass b c l.2) (fun p => c p.2) M
      ((shown r.1, r.2), z)) (normalAt (ctr m r) (onPass b c r.2)) := fun r => by
    have gm : Measurable fun z => guess Y (fun l => onPass b c l.2) (fun p => c p.2) M ((shown r.1, r.2), z) :=
      measurable_guess.comp measurable_prodMk_left
    have i3 : Integrable (fun z => ∑ x ∈ Y (shown r.1, r.2), |ellN x (onPass b c r.2) (fun p => c p.2) z|)
        (normalAt (ctr m r) (onPass b c r.2)) := integrable_finsetSum _ fun x _ => (i1 r x).abs
    exact integrable_of_le_of_le gm.aestronglyMeasurable (ae_of_all _ fun z => (lg r z).1)
      (ae_of_all _ fun z => (lg r z).2) (i2 r) i3
  have t1 := test_filled P shown m b c q0 q1 ω hL loss (ψ := guess Y (fun l => onPass b c l.2) (fun p => c p.2) M)
    measurable_guess (fun p => by
      simp only [guess, mk]
      rw [Finset.sum_congr rfl fun x hx => by rw [ellN_mask _ (idle _ x hx)]]) gi
    (lintegral_exp_guess hYM (fun l => hop b hb l.2) fun p => hc _)
  obtain ⟨c', hc'⟩ : ∃ c' : n → ℝ≥0, c' = fun i => c i / (1 + t) := ⟨_, rfl⟩
  have c'0 : ∀ i, 0 < c' i := fun i => by rw [hc']; exact div_pos (hc i) (by positivity)
  have z1 : Measurable fun p : (View × (J → Bool)) × (J × n → ℝ) =>
      ellN 0 (onPass c' c p.1.2) (fun p => c p.2) p.2 :=
    measurable_from_prod_countable_right fun l => by simp only; fun_prop
  have z2 : ∀ l : View × (J → Bool), ∫⁻ z, ENNReal.ofReal (Real.exp (ellN 0 (onPass c' c l.2) (fun p => c p.2) z))
      ∂normal (fun p : J × n => c p.2) ≤ 1 := fun l => by
    have := lintegral_exp_add_ellN (T := fun p : J × n => c p.2) 0 0 (hop c' c'0 l.2) fun p => hc p.2
    simp only [zero_add, Real.exp_zero, ENNReal.ofReal_one] at this
    exact this.le
  have t2 := test_filled P shown m b c q0 q1 ω hL loss z1
    (fun p => ellN_mask (b := c') (c := c) p.1.2 (y := 0) (fun _ _ => rfl) p.2)
    (fun r => integrable_ellN (ctr m r) 0 (onPass b c r.2) (onPass c' c r.2) fun p => c p.2) z2
  simp only [hc'] at t2
  set cap : ℝ := ∑ i, Real.log (c i / b i) / 2 - Fintype.card n * t / 4 with hcap
  have tot : ∑ r, wt P q r * ((∑ j, if r.2 j then cap else 0) - Real.log M) ≤ L + L / t := by
    refine le_trans ?_ (add_le_add t1 (div_le_div_of_nonneg_right t2 t.2))
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [mul_div_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (w0 r)
    have a1 := integral_mono (i2 r) (gi r) fun z => (lg r z).1
    rw [integral_sub (i1 r _) (integrable_const _)] at a1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at a1
    have a2 := two_tests m b c ht hb hc r
    linarith
  have eQ : ∑ r, wt P q r * ∑ j, (if r.2 j then cap else 0) = (∑ j, ∫ r, q r j ∂P) * cap := by
    simp only [wt, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum, integral_fintype Integrable.of_finite,
      Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm (γ := J)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, sum_pattern_at (fun j (t : Bool) => if t then q r j else 1 - q r j) j cap]
    simp
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_wt, eQ, one_mul] at tot
  rw [hcap, mul_sub] at tot
  have : L * (1 + 1 / t) = L + L / t := by ring
  rw [this, mul_div_assoc, mul_assoc, ← mul_div_assoc (Fintype.card n : ℝ)]
  linarith

omit q0 q1 in
theorem normalSimulator_holds : NormalSimulatorClaim := by
  intro Run View _ _ _ _ _ _ J K M P _ shown q m b c L t hb hc q0 q1 hL ht hM ω _ loss Q
  have := normal_general P shown m b c q0 q1 (t := ⟨t, ht.le⟩) hb hc hL ht hM ω loss
  simp only [Fintype.card_fin] at this
  exact this

end LowerBounds.Squares

end
