import Moulin.Proof.Lines.Chain.GameNoise
import Moulin.Proof.Lines.Chain.GameProg
open Common
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Trees
open Classical Function MeasureTheory Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Shared.Games Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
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

def unit (lift : ℕ) : ℝ := q * lift / P
def seen (r : Row) (A : Mat) (μ : RealPair) (w : Vec 6 Fq) (y : Moulin.Rejection.RealPair) : PMF Pair :=
  onCoset A (gaussAt (rest r.d1 r.lift1) (rest r.d2 r.lift2) (μ + (unit r.lift1 • y.1, unit r.lift2 • y.2))) w
theorem meas_seen (r : Row) (A : Mat) (μ : RealPair) (w : Vec 6 Fq) : Meas (seen r A μ w) :=
  meas_given (meas_gaussAt _ _
    (fun i => measurable_const.add (((measurable_pi_apply i).comp measurable_fst).const_mul _))
    fun i => measurable_const.add (((measurable_pi_apply i).comp measurable_snd).const_mul _)) _
def around (r : Row) (A : Mat) (μ : RealPair) (w : Vec 6 Fq) (d : Moulin.Rejection.RealPair) : PMF Pair :=
  onCoset A (gaussAt (rest r.d1 r.lift1) (rest r.d2 r.lift2) (μ + d)) w
theorem meas_around (r : Row) (A : Mat) (μ : RealPair) (w : Vec 6 Fq) : Meas (around r A μ w) :=
  meas_given (meas_gaussAt _ _ (fun i => measurable_const.add ((measurable_pi_apply i).comp measurable_fst))
    fun i => measurable_const.add ((measurable_pi_apply i).comp measurable_snd)) _
theorem mix_map {Y Z L : Type} [MeasurableSpace Y] [MeasurableSpace Z] [Inhabited L] [Countable L] (ν : Measure Y)
    [IsProbabilityMeasure ν] {f : Y → Z} (hf : Measurable f) {K : Z → PMF L} (hK : Meas K) :
    mix ν (fun y => K (f y)) = mix (ν.map f) K := by
  have : IsProbabilityMeasure (ν.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  ext b
  rw [mix_apply ν (fun b => (hK b).comp hf), mix_apply _ hK, lintegral_map (hK b) hf]

theorem gain_eq (lift : ℕ) : gain lift = unit lift * √(Kit.src.variance / Kit.src.split) := rfl
theorem unit_shift {lift sc : ℕ} (h : q * lift * (2 * sc) + 1 = P) (v : ℤ) :
    unit lift * ((2 * sc * v : ℤ) / (1 - 1 / P)) = v := by
  have e : (q * lift * (2 * sc) : ℝ) = P - 1 := by rw [← h]; push_cast; ring
  have p : (1 : ℝ) < P := by norm_num
  have : (P : ℝ) - 1 ≠ 0 := (sub_pos.2 p).ne'
  have : (P : ℝ) ≠ 0 := by positivity
  rw [unit]; push_cast; field_simp
  linear_combination v * e
theorem row_lift (cls : Class) : q * cls.row.lift1 * (2 * cls.row.sc1) + 1 = P ∧ q * cls.row.lift2 * (2 * cls.row.sc2) + 1 = P := by
  rcases Class.stock_cases cls with ⟨w, d, e⟩ | ⟨w, d, e⟩ <;> rw [e] <;>
    exact ⟨by simp only [Class.stock]; decide, by simp only [Class.stock]; decide⟩
theorem centre_eq (r : Row) (τ : Attempt) : centre r τ =
    centre r { τ with x := 0 } + ((unit r.lift1 • (Moulin.Rejection.real τ.x).1, unit r.lift2 • (Moulin.Rejection.real τ.x).2) : RealPair) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp only [centre, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, Moulin.Rejection.real,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, zero_add] <;> push_cast <;> field_simp <;> ring

theorem blur_eq (r : Row) (A : Mat) (τ : Attempt) (x : Pair) (hx : τ.x = x) (Tt : Moulin.Rejection.Test (Fp × Chal) 1)
    (a : Fp × Chal) (v : RealPair) (hv : ((unit r.lift1 • (Tt.ν a).1, unit r.lift2 • (Tt.ν a).2) : RealPair) = v)
    (w : Vec 6 Fq) : blur r A (centre r τ + v) w = Game.shown Kit.src Tt a (seen r A (centre r { τ with x := 0 }) w) x := by
  set c0 := centre r { τ with x := 0 }
  set c1 : RealPair := c0 + ((unit r.lift1 • (Moulin.Rejection.real x + Tt.ν a).1, unit r.lift2 • (Moulin.Rejection.real x + Tt.ν a).2) : RealPair)
  have : IsProbabilityMeasure (MoulinTracked.Rejection.noise Kit.src) := by unfold MoulinTracked.Rejection.noise Common.normal; infer_instance
  have mS : Measurable fun ε : Moulin.Rejection.RealPair =>
      ((unit r.lift1 • ε.1, unit r.lift2 • ε.2) : Moulin.Rejection.RealPair) := by fun_prop
  have mG : Measurable fun z : Fin 2816 → ℝ => (((unit r.lift1 * √(Kit.src.variance / Kit.src.split)) •
      (fun k : Fin 1280 => z ⟨k, by omega⟩), (unit r.lift2 * √(Kit.src.variance / Kit.src.split)) •
      (fun k : Fin 1536 => z ⟨1280 + k, by omega⟩)) : Moulin.Rejection.RealPair) := by fun_prop
  have e1 : Game.shown Kit.src Tt a (seen r A c0 w) x = mix (MoulinTracked.Rejection.noise Kit.src) fun ε =>
      around r A c1 w ((unit r.lift1 • ε.1, unit r.lift2 • ε.2)) := by
    refine congrArg (mix _) (funext fun ε => congrArg (onCoset A · w) (congrArg _ ?_))
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
      simp only [c1, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  rw [e1, mix_map _ mS (meas_around r A c1 w), Game.noise_scaled, ← mix_map _ mG (meas_around r A c1 w)]
  refine congrArg (mix _) (funext fun z => congrArg (onCoset A · w) (congrArg _ ?_))
  rw [centre_eq r τ, hx, ← hv]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp only [c1, c0, gain_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
end Moulin.Proof.Lines.Trees
