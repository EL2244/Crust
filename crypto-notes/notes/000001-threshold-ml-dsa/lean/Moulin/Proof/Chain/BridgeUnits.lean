import Moulin.Proof.Chain.BridgeProg
open Common Moulin.Proof.Nonce Moulin.Proof.Window
noncomputable section
namespace Moulin.Proof.Trees
open Classical Function MeasureTheory Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Shared.Games Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (RealPair gaussAt onCoset chance)
open scoped ENNReal

section
variable {O N N' : Type} [MeasurableSpace O]
def Meas (κ : O → PMF N) : Prop := ∀ c, Measurable fun y => κ y c
theorem meas_bind [Countable N] {κ : O → PMF N} {f : O → N → PMF N'} (h : Meas κ) (h' : ∀ a, Meas (f · a)) :
    Meas fun y => κ y >>= f y := fun c => by
  show Measurable fun y => ∑' a, κ y a * f y a c
  exact Measurable.tsum fun a => (h a).mul (h' a c)
theorem meas_each [Countable N] {n : ℕ} {f : O → Fin n → PMF N} (h : ∀ i, Meas (f · i)) : Meas fun y => each n (f y) := by
  induction n with
  | zero => exact fun _ => measurable_const
  | succ n ih => exact meas_bind (h 0) fun _ => meas_bind (ih fun i => h i.succ) fun _ _ => measurable_const
theorem meas_gauss (s : ℝ) {u : O → ℝ} (hu : Measurable u) : Meas fun y => gauss s (u y) := fun c => by
  let w (y : O) (x : ℤ) := ENNReal.ofReal (Real.exp (-(x - u y) ^ 2 / (2 * s ^ 2)))
  have m (x) : Measurable (w · x) := by fun_prop
  have t : Measurable fun y => ∑' x, w y x := Measurable.tsum m
  have e (y) : gauss s (u y) c =
      if (∑' x, w y x) ≠ 0 ∧ (∑' x, w y x) ≠ ⊤ then w y c * (∑' x, w y x)⁻¹ else (pure 0 : PMF ℤ) c := by
    unfold gauss; dsimp only; split_ifs <;> rfl
  simp only [e]
  exact .ite ((t (measurableSet_singleton 0)).compl.inter (t (measurableSet_singleton ⊤)).compl) ((m c).mul t.inv)
    measurable_const
theorem meas_given [Countable N] {κ : O → PMF N} (h : Meas κ) (E : N → Prop) : Meas fun y => given (κ y) E := fun c => by
  have m (x) : Measurable fun y => {x | E x}.indicator (κ y) x := by
    by_cases e : x ∈ {x | E x}
    · simpa only [Set.indicator_of_mem e] using h x
    · simpa only [Set.indicator_of_notMem e] using measurable_const
  have e (y) : given (κ y) E c = if ∃ x ∈ {x | E x}, x ∈ (κ y).support then
      {x | E x}.indicator (κ y) c * (∑' x, {x | E x}.indicator (κ y) x)⁻¹ else κ y c := by
    unfold given; split_ifs
    exacts [PMF.filter_apply .., rfl]
  simp only [e]
  refine .ite ?_ ((m c).mul (Measurable.tsum m).inv) (h c)
  rw [Set.ofPred_exists]
  exact .iUnion fun x => (MeasurableSet.const _).inter (h x (measurableSet_singleton 0)).compl
theorem meas_gaussAt (s₁ s₂ : ℝ) {m : O → RealPair} (h₁ : ∀ i, Measurable fun y => (m y).1 i)
    (h₂ : ∀ i, Measurable fun y => (m y).2 i) : Meas fun y => gaussAt s₁ s₂ (m y) :=
  meas_bind (meas_each fun i => meas_gauss _ (h₁ i)) fun _ =>
    meas_bind (meas_each fun i => meas_gauss _ (h₂ i)) fun _ _ => measurable_const
end

def unit (lift : ℕ) : ℝ := q * lift / P / constants.sc
def seen (r : Row) (A : Mat) (i : Fin 4) (μ : RealPair) (w : Vec 6 Fq) (y : Fin 11264 → ℝ) : PMF Pair :=
  onCoset A (gaussAt (rest r.d1 r.lift1) (rest r.d2 r.lift2)
    (μ + (unit r.lift1 • (slice y i).1, unit r.lift2 • (slice y i).2))) w
theorem meas_seen (r : Row) (A : Mat) (i : Fin 4) (μ : RealPair) (w : Vec 6 Fq) : Meas (seen r A i μ w) :=
  meas_given (meas_gaussAt _ _
    (fun _ => measurable_const.add ((measurable_pi_apply _).const_mul _))
    fun _ => measurable_const.add ((measurable_pi_apply _).const_mul _)) _

abbrev source := srcG Nonce.law rho mixer
theorem source_even (b c : Block) : source.w b = source.w c := rfl
theorem sc_pos : 0 < constants.sc := by unfold Cst.sc constants; positivity
theorem sc_sq : constants.sc ^ 2 = (472433829120 * (1 + 1 / 160) : ℝ)⁻¹ := by
  unfold Cst.sc constants; rw [inv_pow, Real.sq_sqrt (by positivity)]
theorem sc_eq : rho * (√11264 : ℝ)⁻¹ / σ = constants.sc := by
  have := rho_nonneg
  have := σ_pos
  rw [← sq_eq_sq₀ (by positivity) sc_pos.le, sc_sq, div_pow, mul_pow, inv_pow, rho_sq, σ_sq,
    Real.sq_sqrt (by positivity), V4]
  norm_num
theorem source_x (b : Block) (g : Fin 11264) : source.x b g = constants.sc * b.nonce g := by
  have s : sgn b.1 g = (sign (b.1 g) : ℤ) := by unfold sgn sign; split_ifs <;> simp
  show rho * (sgn b.1 g * ∑ h, ((√11264 : ℝ)⁻¹ * (Hd g h : ℤ)) * ((tv (b.2 h) : ℝ) / σ)) = _
  rw [← sc_eq, s, Block.nonce, Int.cast_mul, Int.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [Int.cast_mul]; ring
theorem unit_noise (lift : ℕ) : unit lift * √(1 - rho ^ 2) = gain lift := by
  have := sc_pos
  have e : √(1 - rho ^ 2) / constants.sc = √(472433829120 / 160) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, sc_sq, rho_sq, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [unit, gain, ← e]; ring
theorem unit_shift {lift sc : ℕ} (h : q * lift * (2 * sc) + 1 = P) (v : ℤ) :
    unit lift * (constants.sc * (2 * sc * v : ℤ) / (1 - 1 / P)) = v := by
  have := sc_pos
  have e : (q * lift * (2 * sc) : ℝ) = P - 1 := by rw [← h]; push_cast; ring
  have p : (1 : ℝ) < P := by norm_num
  have : (P : ℝ) - 1 ≠ 0 := (sub_pos.2 p).ne'
  have : (P : ℝ) ≠ 0 := by positivity
  rw [unit]; push_cast; field_simp
  linear_combination v * e
theorem row_lift (cls : Class) : q * cls.row.lift1 * (2 * cls.row.sc1) + 1 = P ∧ q * cls.row.lift2 * (2 * cls.row.sc2) + 1 = P := by
  cases cls <;> exact ⟨by decide, by decide⟩
theorem slice_mask (y : Fin 11264 → ℝ) (i : Fin 4) : slice (mask (layout.I i) y) i = slice y i := by
  have m (g : Fin 11264) (h : g.val / 2816 = i) : mask (layout.I i) y g = y g := by
    rw [mask, if_pos (show g ∈ layout.I i from Finset.mem_filter.2 ⟨Finset.mem_univ g, h⟩)]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp only [slice] <;> apply m <;> simp only <;> omega
theorem slice_place (v : RealPair) (i : Fin 4) : slice (place i v) i = v := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · refine (if_pos (by simp only; omega)).trans ((dif_pos (by simp only; omega)).trans (congrArg v.1 (Fin.ext ?_)))
    simp only; omega
  · refine (if_pos (by simp only; omega)).trans ((dif_neg (by simp only; omega)).trans (congrArg v.2 (Fin.ext ?_)))
    simp only; omega

theorem blur_eq {V : Type} (r : Row) (A : Mat) (i : Fin 4) (τ : Attempt) (b : Block) (hx : τ.x = slice b.nonce i) (v : RealPair)
    (w : Vec 6 Fq) (B : Acts layout V) (a : V)
    (hv : (unit r.lift1 • (slice (B.v i a) i).1, unit r.lift2 • (slice (B.v i a) i).2) = v) :
    blur r A i (centre r τ + v) w = shown rho B i a (seen r A i (centre r { τ with x := 0 }) w) (source.x b) := by
  subst hv
  refine congrArg (mix _) (funext fun z => ?_)
  rw [seen, slice_mask]
  congr 2
  have := sc_pos
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp only [centre, hx, slice, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, source_x,
      ← unit_noise, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;>
    simp only [unit] <;> push_cast <;> field_simp <;> ring
theorem shift_real (cls : Class) (s : Pair) (Smax : ℝ) (i : Fin 4) (gv : Fp) {c : Chal} (h : Picked c) :
    (unit cls.row.lift1 • (slice ((acts cls.row s Smax).v i (gv, c)) i).1,
      unit cls.row.lift2 • (slice ((acts cls.row s Smax).v i (gv, c)) i).2) =
    ((fun k => (scale c s.1 k : ℤ), fun k => (scale c s.2 k : ℤ)) : RealPair) := by
  simp only [acts, slice_place, shift, if_pos h]
  exact Prod.ext (funext fun k => unit_shift (row_lift cls).1 _) (funext fun k => unit_shift (row_lift cls).2 _)
theorem gate_real (r : Row) (s : Pair) (Smax : ℝ) (i : Fin 4) (gv : Fp) {c : Chal} (h : Picked c) (b : Block) :
    ((unif Coin).map fun u => decide (Accepts r gv (gv - (logRatio r (slice b.nonce i) s c + u.gn)))) true =
      .ofReal ((acts r s Smax).p i (gv, c) (source.x b)) := by
  have e (g) : source.x b g / constants.sc = b.nonce g := by rw [source_x, mul_div_cancel_left₀ _ sc_pos.ne']
  simp only [acts, e, Int.floor_intCast, not_not_intro h, if_false, implies_true, if_true]
  rw [ENNReal.ofReal_toReal, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  · exact congrArg _ (Set.ext fun u => decide_eq_true_iff)
  · exact (PMF.toOuterMeasure_apply ..).trans_ne (PMF.tsum_coe_indicator_ne_top _ _)
end Moulin.Proof.Trees
