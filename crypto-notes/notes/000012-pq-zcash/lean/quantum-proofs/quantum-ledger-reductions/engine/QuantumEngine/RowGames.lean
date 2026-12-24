import QuantumRewinding.NameHashGames
import QuantumRewinding.HonestInstance
/-! One game for each row: it draws its index. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {ι S D : Type} [Fintype S]
/-- Draw i ∈ s in proportion to w i and play g i. -/
def draw (s : Finset ι) (w : ι → ℝ) (g : ι → Game E F S D) : Game E F S D :=
  (Prog.meas (fun i : s => i.1) fun i => ((√(w i / ∑ j ∈ s, w j) : ℝ) : ℂ) • (1 : E →ₗ[ℂ] E)).bind g
/-- Draw an epoch j < J and a link l < lb uniformly. -/
def grid (J lb : ℕ) (g : ℕ → ℕ → Game E F S D) : Game E F S D := draw (range J ×ˢ range lb) (fun _ => 1) fun x => g x.1 x.2
variable {s : Finset ι} {w : ι → ℝ} {g : ι → Game E F S D}
theorem draw_valid (w0 : ∀ i, 0 ≤ w i) {h : S → D} (hg : ∀ i ∈ s, (g i).Valid h) : (draw s w g).Valid h :=
  Game.Valid.after' _ (fun x => by
    simp only [Prog.wt, Prog.ex_meas, LinearMap.smul_apply, nsmul, Module.End.one_apply, ← sum_mul,
      fun i => Real.sq_sqrt (div_nonneg (w0 i) (sum_nonneg fun j (_ : j ∈ s) => w0 j)), ← sum_div]
    rw [sum_coe_sort s w]
    exact mul_le_of_le_one_left (sq_nonneg _) (div_self_le_one _)) fun k => hg _ k.2
theorem draw_diff (w0 : ∀ i, 0 < w i) (x : E) : ∑ i ∈ s, w i * (g i).diff x = (∑ j ∈ s, w j) * (draw s w g).diff x := by
  simp only [draw, Game.diff_after, Prog.ex_meas, LinearMap.smul_apply, Game.diff_smul, Module.End.one_apply,
    fun i => Real.sq_sqrt (div_nonneg (w0 i).le (sum_nonneg fun j (_ : j ∈ s) => (w0 j).le))]
  rw [sum_coe_sort s fun i => w i / (∑ j ∈ s, w j) * (g i).diff x, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := (sum_pos (fun j _ => w0 j) ⟨i, hi⟩).ne'
  field_simp
theorem grid_valid {J lb : ℕ} {g : ℕ → ℕ → Game E F S D} {h : S → D} (hg : ∀ j l, (g j l).Valid h) : (grid J lb g).Valid h :=
  draw_valid (fun _ => one_pos.le) fun _ _ => hg _ _
theorem grid_diff (J lb : ℕ) (g : ℕ → ℕ → Game E F S D) (x : E) :
    ∑ j ∈ range J, ∑ l ∈ range lb, (g j l).diff x = J * lb * (grid J lb g).diff x := by
  have := draw_diff (s := range J ×ˢ range lb) (g := fun x => g x.1 x.2) (fun _ => one_pos) x
  simpa [sum_product, grid] using this
theorem grid0 {J lb : ℕ} {g : ℕ → ℕ → Game E F S D} {h : S → D} (hg : ∀ j l, (g j l).Valid h) (i : Function.Injective h)
    (x : E) : |∑ _k : Unit, 1 * (grid J lb g).diff x| ≤ 0 := by
  rw [Fintype.sum_unique, one_mul]; exact ((grid_valid hg).adv_inj i x).le
theorem mean_grid {J lb : ℕ} {y C : ℝ} (a : |y| ≤ C) : J * lb * y ≤ J * (lb * C) ∧ 0 ≤ J * (lb * C) :=
  have := (abs_nonneg _).trans a
  ⟨(mul_le_mul_of_nonneg_left ((le_abs_self _).trans a) (by positivity)).trans_eq (mul_assoc _ _ _), by positivity⟩

end QueryEngine
