import Quantum.Proof.ReprogramPlan
import Common.Prog
/-! # The game ReprogramMany on whole tables

A program's mean under the lazy table is its mean over uniform tables, where a set in world true takes the drawn cells
from a new uniform table. One value covers chances and masses: φ is paid at the output and c at each call of set. -/
noncomputable section
namespace Quantum.Reset.Tie
open Classical Common Joint Function
open scoped ENNReal
variable {C D Y α : Type} [Fintype Y] [Nonempty Y]

/-- The mean under the lazy table T. -/
def lazyVal (b : Bool) (φ : α → ℝ≥0∞) (c : PMF (List C × D) → ℝ≥0∞) : ReprogramMany.Player C D Y α → (C → Option Y) → ℝ≥0∞
  | .ret a, _ => φ a
  | .draw p k, T => ∑' x, p x * lazyVal b φ c (k x) T
  | .ask (.ask x) k, T => match T x with
    | some y => lazyVal b φ c (k y) T
    | none => ∑' y, unif Y y * lazyVal b φ c (k y) (update T x (some y))
  | .ask (.set p) k, T => c p + ∑' z, p z * lazyVal b φ c (k z) fun x => if b ∧ x ∈ z.1 then none else T x

theorem tsum_bind {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ : γ → ℝ≥0∞) :
    ∑' a, p.bind f a * φ a = ∑' x, p x * ∑' a, f x a * φ a := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem law_eq (b : Bool) (φ : α → ℝ≥0∞) (P : ReprogramMany.Player C D Y α) (T) :
    ∑' a, ReprogramMany.law b P T a * φ a = lazyVal b φ (fun _ => 0) P T := by
  induction P generalizing T with
  | ret a => rw [ReprogramMany.law, lazyVal, tsum_eq_single a] <;> simp +contextual [PMF.pure_apply]
  | draw p k ih => rw [ReprogramMany.law, lazyVal, tsum_bind]; simp only [ih]
  | ask x k ih =>
    cases x with
    | ask x =>
      rw [ReprogramMany.law, lazyVal]
      cases T x with
      | some y => exact ih y T
      | none => simp only [tsum_bind, ih]
    | set p => rw [ReprogramMany.law, lazyVal, tsum_bind, zero_add]; simp only [ih]

theorem masses_eq (P : ReprogramMany.Player C D Y α) (T) : masses P T = lazyVal false (fun _ => 0) top P T := by
  induction P generalizing T with
  | ret a => rfl
  | draw p k ih => rw [masses, lazyVal]; simp only [ih]
  | ask x k ih =>
    cases x with
    | ask x =>
      rw [masses, lazyVal]
      cases T x with
      | some y => exact ih y T
      | none => simp only [ih]
    | set p => rw [masses, lazyVal]; simp [ih]

variable [Fintype C]
/-- The mean over uniform tables. -/
def mid (F : (C → Y) → ℝ≥0∞) : ℝ≥0∞ := (∑ u, F u) / Fintype.card (C → Y)
/-- The mean on the whole table h. -/
def wholeVal (b : Bool) (φ : α → ℝ≥0∞) (c : PMF (List C × D) → ℝ≥0∞) : ReprogramMany.Player C D Y α → (C → Y) → ℝ≥0∞
  | .ret a, _ => φ a
  | .draw p k, h => ∑' x, p x * wholeVal b φ c (k x) h
  | .ask (.ask x) k, h => wholeVal b φ c (k (h x)) h
  | .ask (.set p) k, h => c p + ∑' z, p z *
      if b then mid fun u => wholeVal b φ c (k z) (reset z.1.toFinset u h) else wholeVal b φ c (k z) h
/-- The table u with the values of T put in. -/
def fill (T : C → Option Y) (u : C → Y) : C → Y := fun x => (T x).getD (u x)

theorem card_ne : ((Fintype.card (C → Y) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
theorem mid_const (a : ℝ≥0∞) : mid (fun _ : C → Y => a) = a := by
  rw [mid, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc,
    ENNReal.div_self card_ne (ENNReal.natCast_ne_top _), mul_one]
omit [Nonempty Y] in
theorem mid_add (F G : (C → Y) → ℝ≥0∞) : mid (fun u => F u + G u) = mid F + mid G := by
  rw [mid, Finset.sum_add_distrib, ENNReal.add_div]; rfl
omit [Nonempty Y] in
theorem mid_mul (a : ℝ≥0∞) (F : (C → Y) → ℝ≥0∞) : mid (fun u => a * F u) = a * mid F := by
  rw [mid, ← Finset.mul_sum, mul_div_assoc]; rfl
omit [Nonempty Y] in
theorem mid_tsum {β : Type} (F : β → (C → Y) → ℝ≥0∞) : mid (fun u => ∑' x, F x u) = ∑' x, mid (F x) := by
  simp only [mid, div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
omit [Nonempty Y] in
theorem mid_sum {β : Type} [Fintype β] (F : β → (C → Y) → ℝ≥0∞) : mid (fun u => ∑ x, F x u) = ∑ x, mid (F x) := by
  simpa only [tsum_fintype] using mid_tsum F
omit [Fintype Y] [Nonempty Y] [Fintype C] in
theorem reset_reset (L : Finset C) (u h : C → Y) : reset L (reset L h u) (reset L u h) = h := by
  funext x; by_cases hx : x ∈ L <;> simp [reset, hx]
omit [Nonempty Y] in
/-- Two uniform tables may trade their cells in L. -/
theorem mid_swap (L : Finset C) (G : (C → Y) → (C → Y) → ℝ≥0∞) :
    (mid fun h => mid fun u => G h (reset L u h)) = mid fun u => mid fun h => G (reset L u h) h := by
  simp only [mid, div_eq_mul_inv, ← Finset.sum_mul]
  congr 2
  rw [Finset.sum_comm (f := fun u h => G (reset L u h) h), ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (C → Y) × (C → Y) → (C → Y) × (C → Y) := fun x => (reset L x.2 x.1, reset L x.1 x.2)
  have he : Involutive e := fun x => Prod.ext (reset_reset ..) (reset_reset ..)
  refine Fintype.sum_bijective e he.bijective _ _ fun x => ?_
  simp only [e, reset_reset]
theorem mid_reset (L : Finset C) (G : (C → Y) → ℝ≥0∞) : (mid fun h => mid fun u => G (reset L u h)) = mid G := by
  rw [mid_swap L fun _ v => G v, mid_const]
/-- A uniform table is a uniform table with a new uniform value at x. -/
theorem mid_update (x : C) (G : Y → (C → Y) → ℝ≥0∞) :
    ∑' y, unif Y y * mid (fun u => G y (update u x y)) = mid fun u => G (u x) u := by
  have hY : ((Fintype.card Y : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∑ y, ∑ u : C → Y, G y (update u x y) = Fintype.card Y * ∑ u : C → Y, G (u x) u := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : Y × (C → Y) → Y × (C → Y) := fun w => (w.2 x, update w.2 x w.1)
    have he : Involutive e := fun w => by simp [e]
    refine Fintype.sum_bijective e he.bijective _ _ fun w => ?_
    simp [e]
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, mid, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [key, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hY (ENNReal.natCast_ne_top _), one_mul]

theorem lazy_whole (b : Bool) (φ : α → ℝ≥0∞) (c) (P : ReprogramMany.Player C D Y α) (T) :
    lazyVal b φ c P T = mid fun u => wholeVal b φ c P (fill T u) := by
  induction P generalizing T with
  | ret a => simp only [lazyVal, wholeVal, mid_const]
  | draw p k ih => simp only [lazyVal, wholeVal, mid_tsum, mid_mul, ih]
  | ask x k ih =>
    cases x with
    | ask x =>
      rw [lazyVal]
      cases hT : T x with
      | some y => simp only [wholeVal, fill, hT, Option.getD_some]; exact ih y T
      | none =>
        have e (y u) : fill (update T x (some y)) u = fill T (update u x y) := by
          funext x'; by_cases h : x' = x
          · subst h; simp [fill, hT]
          · simp [fill, update_of_ne h]
        have e' (u : C → Y) : fill T u x = u x := by simp [fill, hT]
        simp only [ih, e, wholeVal, e']
        exact mid_update x fun y u => wholeVal b φ c (k y) (fill T u)
    | set p =>
      simp only [lazyVal, wholeVal, mid_add, mid_const, mid_tsum, mid_mul, ih]
      congr 1; refine tsum_congr fun z => ?_; congr 1
      cases b with
      | false => simp
      | true =>
        have e (u v : C → Y) : reset z.1.toFinset v (fill T u) =
            fill (fun x => if true = true ∧ x ∈ z.1 then none else T x) (reset z.1.toFinset v u) := by
          funext x'; by_cases h : x' ∈ z.1 <;> simp [fill, reset, h]
        simp only [if_true, e]
        exact (mid_reset _ fun v => wholeVal true φ c (k z) (fill _ v)).symm
end Quantum.Reset.Tie
