import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
namespace Graupel.Proof.Head.Cells
open Set Finset

noncomputable def ev (cs : List ℚ) (x : ℝ) : ℝ := cs.foldr (fun c a => c + x * a) 0
@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] theorem ev_cons (c : ℚ) (cs : List ℚ) (x : ℝ) : ev (c :: cs) x = c + x * ev cs x := rfl
theorem ev_range (n : ℕ) (f : ℕ → ℚ) (x : ℝ) : ev ((List.range n).map f) x = ∑ j ∈ range n, (f j : ℝ) * x ^ j := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ev_cons, ih, sum_range_succ', mul_sum]
    simp only [Function.comp, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1; exact sum_congr rfl fun j _ => by ring

def add : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | c :: a, d :: b => (c + d) :: add a b
theorem ev_add (a b : List ℚ) (x : ℝ) : ev (add a b) x = ev a x + ev b x := by
  induction a generalizing b with
  | nil => simp [add]
  | cons c a ih => cases b with
    | nil => simp [add]
    | cons d b => simp [add, ih]; ring
def smul (r : ℚ) (a : List ℚ) : List ℚ := a.map (r * ·)
theorem ev_smul (r : ℚ) (a : List ℚ) (x : ℝ) : ev (smul r a) x = r * ev a x := by
  induction a with
  | nil => simp [smul]
  | cons c a ih => simp only [smul, List.map_cons, ev_cons] at ih ⊢; rw [ih]; push_cast; ring
def dv : List ℚ → List ℚ
  | [] => []
  | _ :: a => add a (0 :: dv a)
theorem ev_dv (a : List ℚ) (x : ℝ) : HasDerivAt (ev a) (ev (dv a) x) x := by
  induction a with
  | nil => exact hasDerivAt_const x (0 : ℝ)
  | cons c a ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (c : ℝ)
    have e : ev (dv (c :: a)) x = 1 * ev a x + id x * ev (dv a) x := by
      show ev (add a (0 :: dv a)) x = _
      rw [ev_add, ev_cons]; simp
    rw [e]; exact h

def pair (cs : List ℚ) (m h : ℚ) : ℚ × ℚ := cs.foldr (fun c p => (c + m * p.1, h * |p.1| + (|m| + h) * p.2)) (0, 0)
theorem pair_spec (cs : List ℚ) (m h : ℚ) {x : ℝ} (hx : |x - m| ≤ h) :
    |ev cs x - (pair cs m h).1| ≤ (pair cs m h).2 := by
  induction cs with
  | nil => simp [pair]
  | cons c cs ih =>
    show |(c + x * ev cs x) - ((c + m * (pair cs m h).1 : ℚ) : ℝ)| ≤
      ((h * |(pair cs m h).1| + (|m| + h) * (pair cs m h).2 : ℚ) : ℝ)
    push_cast
    have e : (c + x * ev cs x) - (c + m * ((pair cs m h).1 : ℝ)) =
      (x - m) * (pair cs m h).1 + x * (ev cs x - (pair cs m h).1) := by ring
    have hx' : |x| ≤ |(m : ℝ)| + h := by
      have := abs_add_le (m : ℝ) (x - m); rw [add_sub_cancel] at this; linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      (mul_le_mul hx' ih (abs_nonneg _) ((abs_nonneg x).trans hx'))
def cells (cs : List ℚ) (a h : ℚ) (n : ℕ) (lo hi : ℚ) : Bool := (List.range n).all fun i =>
  decide (lo ≤ (pair cs (a + (2 * i + 1) * h) h).1 - (pair cs (a + (2 * i + 1) * h) h).2) &&
  decide ((pair cs (a + (2 * i + 1) * h) h).1 + (pair cs (a + (2 * i + 1) * h) h).2 ≤ hi)
theorem cells_spec {cs : List ℚ} {a h lo hi : ℚ} {n : ℕ} (ok : cells cs a h (n + 1) lo hi = true) {x : ℝ}
    (h1 : (a : ℝ) ≤ x) (h2 : x ≤ a + 2 * (n + 1) * h) : (lo : ℝ) ≤ ev cs x ∧ ev cs x ≤ hi := by
  have find : ∀ k : ℕ, x ≤ a + 2 * (k + 1) * h → ∃ i ≤ k, |x - ((a + (2 * (i : ℕ) + 1) * h : ℚ) : ℝ)| ≤ h := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨0, le_rfl, by push_cast at hk ⊢; rw [abs_le]; constructor <;> linarith⟩
    | succ k ih =>
      intro hk
      by_cases c : x ≤ a + 2 * (k + 1) * h
      · obtain ⟨i, hi, e⟩ := ih c; exact ⟨i, by omega, e⟩
      · exact ⟨k + 1, le_rfl, by push_cast at hk ⊢; rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨i, hi, e⟩ := find n h2
  have k := List.all_eq_true.1 ok i (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at k
  have s := abs_le.1 (pair_spec cs _ h e)
  have k1 := (Rat.cast_le (K := ℝ)).2 k.1
  have k2 := (Rat.cast_le (K := ℝ)).2 k.2
  rw [Rat.cast_sub] at k1; rw [Rat.cast_add] at k2
  constructor <;> linarith [s.1, s.2]

theorem lipschitz {cs : List ℚ} {a b L : ℝ} (bd : ∀ x ∈ Set.Icc a b, |ev (dv cs) x| ≤ L) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |ev cs y - ev cs x| ≤ L * |y - x| :=
  (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := ev cs)
    (fun z _ => (ev_dv cs z).hasDerivWithinAt) bd hx hy
theorem taylor {cs : List ℚ} {a b L : ℝ} (bd : ∀ x ∈ Set.Icc a b, |ev (dv (dv cs)) x| ≤ L) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |ev cs y - ev cs x - (y - x) * ev (dv cs) x| ≤ L / 2 * (y - x) ^ 2 := by
  have der (t : ℝ) : HasDerivAt (fun t => ev cs (x + t * (y - x)) - ev cs x - t * ((y - x) * ev (dv cs) x))
      (ev (dv cs) (x + t * (y - x)) * (y - x) - (y - x) * ev (dv cs) x) t := by
    have h1 : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).mul_const (y - x)).const_add x
    have h2 : HasDerivAt (fun t : ℝ => t * ((y - x) * ev (dv cs) x)) ((y - x) * ev (dv cs) x) t := by
      simpa using (hasDerivAt_id t).mul_const ((y - x) * ev (dv cs) x)
    exact (((ev_dv cs _).comp t h1).sub_const _).sub h2
  have top (t : ℝ) : HasDerivAt (fun t : ℝ => L / 2 * (y - x) ^ 2 * t ^ 2) (L * (y - x) ^ 2 * t) t := by
    have h := (hasDerivAt_pow 2 t).const_mul (L / 2 * (y - x) ^ 2)
    rwa [show L / 2 * (y - x) ^ 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = L * (y - x) ^ 2 * t by norm_num; ring] at h
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => (der t).hasDerivWithinAt) (by simp) top
    (fun t ht => by
      have m : x + t * (y - x) ∈ Set.Icc a b := (convex_Icc a b).add_smul_sub_mem hx hy ⟨ht.1, ht.2.le⟩
      have l := lipschitz bd hx m
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] at l
      rw [Real.norm_eq_abs, mul_comm (y - x) (ev _ x), ← sub_mul, abs_mul, ← sq_abs (y - x)]
      nlinarith [mul_le_mul_of_nonneg_right l (abs_nonneg (y - x))]) (right_mem_Icc.2 zero_le_one)
  simpa using key
end Graupel.Proof.Head.Cells
