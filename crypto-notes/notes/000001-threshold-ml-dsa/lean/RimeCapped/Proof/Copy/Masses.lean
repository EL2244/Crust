import RimeCapped.Proof.Basics
/-! # Families of draws whose masses are measurable in a parameter -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Common Row
open scoped ENNReal
variable {X α β : Type} [MeasurableSpace X] {n : ℕ} {ρ : Row}

/-- Each mass is measurable in the parameter. -/
def Varies (f : X → PMF β) : Prop := ∀ b, Measurable fun x => f x b
namespace Varies
variable {f : X → PMF α}
theorem const (p : PMF β) : Varies fun _ : X => p := fun _ => measurable_const
theorem comp {Y : Type} [MeasurableSpace Y] (h : Varies f) {u : Y → X} (hu : Measurable u) : Varies fun y => f (u y) :=
  fun b => (h b).comp hu
theorem mean [Countable α] (h : Varies f) {g : X → α → ℝ≥0∞} (hg : ∀ a, Measurable fun x => g x a) :
    Measurable fun x => mean (f x) (g x) := Measurable.tsum fun a => (h a).mul (hg a)
theorem bind [Countable α] (h : Varies f) {g : X → α → PMF β} (hg : ∀ a, Varies fun x => g x a) :
    Varies fun x => (f x).bind (g x) := fun b => by
  simp only [bind_apply']; exact h.mean fun a => hg a b
theorem map [Countable α] (h : Varies f) (u : α → β) : Varies fun x => u <$> f x := fun b => by
  simp only [map_apply']; exact h.mean fun _ => measurable_const
theorem each {f : X → Fin n → PMF α} (h : ∀ i, Varies fun x => f x i) : Varies fun x => each n (f x) := fun b => by
  simp only [Gauss.each_eq]; exact Finset.measurable_prod _ fun i _ => h i _
theorem ite {g : X → PMF α} (h : Varies f) (h' : Varies g) (c : Prop) [Decidable c] : Varies fun x => if c then f x else g x := by
  split_ifs; exacts [h, h']
theorem given [Countable α] (h : Varies f) (test : α → Prop) : Varies fun x => given (f x) test := fun a => by
  have m : Measurable fun x => (f x).toOuterMeasure {a | test a} := by
    simp only [← mean_ind]; exact h.mean fun _ => measurable_const
  have e (x : X) : Common.given (f x) test a = if (f x).toOuterMeasure {a | test a} = 0 then f x a else
      (if test a then f x a else 0) * ((f x).toOuterMeasure {a | test a})⁻¹ := by
    by_cases z : (f x).toOuterMeasure {a | test a} = 0
    · rw [if_pos z, given_of_null z]
    · rw [if_neg z, given_apply z]
  simp only [e]
  refine Measurable.ite (m (measurableSet_singleton 0)) (h a) (Measurable.mul ?_ m.inv)
  split_ifs; exacts [h a, measurable_const]
/-- Weights that are normalised if their sum allows it. -/
theorem normalize [Countable α] {w : X → α → ℝ≥0∞} (hw : ∀ a, Measurable fun x => w x a) (p : PMF α) :
    Varies fun x => if h : tsum (w x) ≠ 0 ∧ tsum (w x) ≠ ⊤ then PMF.normalize (w x) h.1 h.2 else p := fun a => by
  have m : Measurable fun x => tsum (w x) := Measurable.tsum hw
  have e (x : X) : (if h : tsum (w x) ≠ 0 ∧ tsum (w x) ≠ ⊤ then PMF.normalize (w x) h.1 h.2 else p) a =
      if tsum (w x) ≠ 0 ∧ tsum (w x) ≠ ⊤ then w x a * (tsum (w x))⁻¹ else p a := by
    split_ifs; exacts [PMF.normalize_apply .., rfl]
  simp only [e]
  exact Measurable.ite ((m (measurableSet_singleton 0).compl).inter (m (measurableSet_singleton ⊤).compl))
    ((hw a).mul m.inv) measurable_const
theorem partly [Countable α] {w : X → α → ℝ≥0∞} (hw : ∀ a, Measurable fun x => w x a) : Varies fun x => partly (w x) :=
  normalize (w := fun x (o : Option α) => o.elim (1 - tsum (w x)) (w x))
    (fun | none => (Measurable.tsum hw).const_sub 1 | some a => hw a) _
theorem tries [Countable α] {f : X → PMF (Option α)} (h : Varies f) : ∀ m, Varies fun x => tries (f x) m
  | 0 => const _
  | m + 1 => h.bind fun | none => tries h m | some _ => const _
theorem gauss (s : ℝ) {u : X → ℝ} (hu : Measurable u) : Varies fun x => gauss s (u x) :=
  normalize (w := fun x (k : ℤ) => ENNReal.ofReal (Real.exp (-(k - u x) ^ 2 / (2 * s ^ 2)))) (fun _ => by fun_prop) _
theorem roundTo (d : ℕ) (v N : ℝ) (a : Fq) {u : X → ℝ} (hu : Measurable u) : Varies fun x => roundTo d v N a (u x) :=
  partly fun k => by
    split_ifs
    · unfold dens; fun_prop
    · exact measurable_const
theorem indep₂ {f : X → Fin (5 * 256) → PMF ℤ} {g : X → Fin (6 * 256) → PMF ℤ} (h : ∀ i, Varies fun x => f x i)
    (h' : ∀ i, Varies fun x => g x i) : Varies fun x => indep₂ (f x) (g x) :=
  (each h).bind fun _ => (each h').bind fun _ => const _
variable {h : X → Centre} (hh : Measurable h)
include hh
theorem coarse (e N : ℝ) (A : Mat) (t : Vec 6 Fq) : Varies fun x => ρ.coarse e N A t (h x) :=
  (each fun i => gauss _ ((measurable_pi_apply i).comp hh.fst)).bind fun _ =>
    (each fun p => roundTo _ _ _ _ ((measurable_pi_apply p).comp hh.snd)).bind fun _ => const _
theorem finer (e : ℝ) (A : Mat) (t : Vec 6 Fq) (y : Pair) (I : Places ρ.m) : Varies fun x => finer e A t (h x) y I := by
  refine (each fun p => ite (map (roundTo _ _ _ _ ?_) _) (const _) _).map _
  have := (measurable_pi_apply p).comp hh.snd
  exact this.add (((measurable_const.sub this).mul_const _).div_const _)
theorem onCoset (e : ℝ) (A : Mat) (I : Places ρ.m) (w : Vec 6 Fq) : Varies fun x => onCoset e A (h x) I w := by
  unfold Row.onCoset
  exact given (indep₂ (fun i => gauss _ ((measurable_pi_apply i).comp hh.fst))
    fun p => gauss _ ((measurable_pi_apply p).comp hh.snd)) _
end Varies
end RimeCapped
