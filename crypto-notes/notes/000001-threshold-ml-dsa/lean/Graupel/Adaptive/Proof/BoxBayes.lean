import Graupel.Adaptive.Statement.Box
import Graupel.Adaptive.Proof.Bayes
import Common.Tools.Hybrid
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common
open scoped ENNReal
variable {N : ℕ} {α β : Type}

def Value.law (x : Value N) (i : Fin N) : PMF ℤ := gauss x.σ (x.c i)
abbrev Held (N : ℕ) := List (Value N × (Fin N → ℤ))
/-- The mean of G over hidden draws, on the event that they have the listed sums. -/
def upon : List (Value N × ℤ) → (Held N → ℝ≥0∞) → ℝ≥0∞
  | [], G => G []
  | (x, R) :: s, G => mean (each N x.law) fun y => ind (∑ i ∈ x.H, y i = R) * upon s fun t => G ((x, only x.H y) :: t)
def mass : List (Value N × ℤ) → ℝ≥0∞
  | [] => 1
  | (x, R) :: s => total x.law x.H R * mass s
def postBox (ok : Value N → Prop) := lateBox ok (fun x => total x.law x.H) fun x => post x.law x.H

theorem upon_mean (d : PMF β) (k : β → ℝ≥0∞) : ∀ (s : List (Value N × ℤ)) (G : β → Held N → ℝ≥0∞),
    upon s (fun t => mean d fun b => k b * G b t) = mean d fun b => k b * upon s (G b)
  | [], _ => rfl
  | (x, R) :: s, G => by
    simp only [upon, upon_mean d k s, ← mean_mul]
    rw [mean_comm]
    simp only [mul_left_comm]

theorem upon_const (c : ℝ≥0∞) : ∀ s : List (Value N × ℤ), upon s (fun _ => c) = mass s * c
  | [] => (one_mul c).symm
  | (x, R) :: s => by simp only [upon, upon_const c s, mean_mul_const, mass, total_apply, mul_assoc]

theorem upon_fall (i : Fin N) : ∀ (s : List (Value N × ℤ)) (F : List (Option ℤ) → Held N → ℝ≥0∞)
    (c : List (Option ℤ) × List (Value N × ℤ) → ℝ≥0∞), (∀ r, upon r.2 (F r.1) = mass r.2 * c r) →
    upon s (fun t => F (t.map fun a => if a.1.Falls i then some (a.2 i) else none)
      (t.map fun a => if a.1.Falls i then (a.1.less i, only (a.1.H.erase i) a.2) else a)) =
      mass s * mean (fallAll (fun x => post x.law x.H) i s) c
  | [], F, c, h => by simpa [fallAll, upon] using h ([], [])
  | (x, R) :: s, F, c, h => by
    by_cases g : x.Falls i
    · simp only [upon, fallAll, List.map_cons, if_pos g, mean_bind, mean_map, mass]
      rw [mean_each_update x.law i]
      have e1 (y : Fin N → ℤ) (a : ℤ) : only x.H (update y i a) i = a := by simp [only, g.1]
      have e2 (y : Fin N → ℤ) (a : ℤ) : only (x.H.erase i) (only x.H (update y i a)) = only (x.H.erase i) y := by
        funext j
        by_cases m : j ∈ x.H.erase i
        · simp only [only, if_pos m, if_pos (mem_of_mem_erase m), update_of_ne (ne_of_mem_erase m)]
        · simp only [only, if_neg m]
      simp only [e1, e2, sum_update g.1, ← upon_mean]
      have ih (a : ℤ) := upon_fall i s (fun l u => mean (each N x.law) fun y => ind (∑ j ∈ x.H.erase i, y j = R - a) *
          F (some a :: l) ((x.less i, only (x.H.erase i) y) :: u))
        (fun r => total x.law (x.H.erase i) (R - a) * c (some a :: r.1, (x.less i, R - a) :: r.2)) fun r => by
          rw [upon_mean]
          exact (h (some a :: r.1, (x.less i, R - a) :: r.2)).trans (by simp only [mass]; rw [mul_left_comm, mul_assoc]; rfl)
      simp only [ih, mean_mul]
      rw [mean, mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => ?_
      have := total_mul_post x.law g.1 R a
      rw [weight] at this
      rw [← mul_assoc (x.law i a), ← this]
      ring
    · simp only [upon, fallAll, List.map_cons, if_neg g, mean_map, mass, ← upon_mean]
      rw [upon_fall i s (fun l u => mean (each N x.law) fun y => ind (∑ j ∈ x.H, y j = R) * F (none :: l) ((x, only x.H y) :: u))
        (fun r => total x.law x.H R * c (none :: r.1, (x, R) :: r.2)) fun r => by
          rw [upon_mean]
          exact (h (none :: r.1, (x, R) :: r.2)).trans (by simp only [mass]; rw [mul_left_comm, mul_assoc]), mean_mul]
      ring

theorem upon_run (w : Value N → Prop) (g : α → ℝ≥0∞) (p : Prog (Ask N) Ask.Reply α) : ∀ s : List (Value N × ℤ),
    upon s (fun t => mean (lawWith (realBox w) p t) fun r => g r.1) = mass s * mean (lawWith (postBox w) p s) fun r => g r.1 := by
  induction p with
  | ret a => intro s; simp only [lawWith_ret, mean_pure, upon_const]
  | draw d k ih =>
    intro s
    have := upon_mean d (fun _ => 1) s fun b t => mean (lawWith (realBox w) (k b) t) fun r => g r.1
    simp only [one_mul] at this
    simp only [lawWith_draw, mean_bind, this, ih, mean_mul]
  | ask z k ih =>
    intro s
    simp only [lawWith_ask, mean_bind]
    cases z with
    | corrupt i =>
      simp only [realBox, mean_pure, postBox, lateBox]
      exact upon_fall i s (fun l t => mean (lawWith (realBox w) (k l) t) fun r => g r.1) _ fun r => ih r.1 r.2
    | close x =>
      by_cases f : w x
      swap
      · simp only [realBox, postBox, lateBox, if_neg f, mean_pure]; exact ih 0 s
      simp only [realBox, postBox, lateBox, if_pos f, mean_map]
      have := upon_mean (each N x.law) (fun _ => 1) s fun y t =>
        mean (lawWith (realBox w) (k (∑ i ∈ x.H, y i)) ((x, only x.H y) :: t)) fun r => g r.1
      simp only [one_mul] at this
      refine this.trans ?_
      have e (y : Fin N → ℤ) : (upon s fun t => mean (lawWith (realBox w) (k (∑ i ∈ x.H, y i)) ((x, only x.H y) :: t)) fun r => g r.1) =
          ∑' R : ℤ, ind (∑ i ∈ x.H, y i = R) * upon s fun t => mean (lawWith (realBox w) (k R) ((x, only x.H y) :: t)) fun r => g r.1 := by
        rw [tsum_eq_single (∑ i ∈ x.H, y i) fun R hR => by rw [ind_neg (Ne.symm hR), zero_mul], ind_pos rfl, one_mul]
      simp only [e]
      rw [mean, mean]
      simp only [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun R => (ih R ((x, R) :: s)).trans ?_
      simp only [mass, postBox]
      ring

theorem result_real (w : Value N → Prop) (p : Prog (Ask N) Ask.Reply α) : result (realBox w) p = result (postBox w) p :=
  ext_mean fun g => by simpa [result, upon, mass] using upon_run w g p []

end Graupel.Adaptive
