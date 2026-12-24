import DepthBound.Amp
import DepthBound.Accumulate
/-! A run with diagonal queries, and its compressed form. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

/-- An attacker whose batch s multiplies the basis state w by a number chi s w x (H x) for each input x in ask s w. -/
structure Core (W X Y : Type) [Fintype W] where
  S : ℕ
  init : W → ℂ
  stage : ℕ → Matrix W W ℂ
  wid : ℕ → W → ℕ
  ask : ℕ → W → Finset X
  chi : ℕ → W → X → Y → ℂ
  init_le : ∑ w, ‖init w‖ ^ 2 ≤ 1
  con : ∀ t, Con (stage t)
  keep : ∀ t w' w, stage t w' w ≠ 0 → ∀ s < t, wid s w' = wid s w
  ask_le : ∀ s w, (ask s w).card ≤ wid s w
  chi_le : ∀ s w x y, ‖chi s w x y‖ ≤ 1

variable {W X Y : Type} [Fintype W] [Fintype X] [Fintype Y] [Nonempty Y]

namespace Core
variable (C : Core W X Y)
def state (H : X → Y) : ℕ → W → ℂ
  | 0 => C.stage 0 *ᵥ C.init
  | t + 1 => C.stage (t + 1) *ᵥ fun w => (∏ x ∈ C.ask t w, C.chi t w x (H x)) * state H t w
def final (H : X → Y) : W → ℂ := C.state H C.S
omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem state_le (H : X → Y) (t : ℕ) : ∑ w, ‖C.state H t w‖ ^ 2 ≤ 1 := by
  induction t with
  | zero => exact (con_iff.1 (C.con 0) _).trans C.init_le
  | succ t ih =>
    refine (con_iff.1 (C.con _) _).trans (le_trans (Finset.sum_le_sum fun w _ => ?_) ih)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul, norm_prod]
    exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => C.chi_le _ _ _ _)
/-- The matrices of batch s. -/
def u (s : ℕ) (w : W) (x : X) : Matrix (Option Y) (Option Y) ℂ := qmat (C.chi s w x)
omit [Fintype X] in
theorem u_good (s w x) : Good (C.u s w x) := good_qmat (C.chi_le s w x)
/-- A predicate or function of the widths of batches 0 to s. -/
def LogOnly {α : Type} (s : ℕ) (f : W → α) : Prop := ∀ w w', (∀ s' ≤ s, C.wid s' w = C.wid s' w') → f w = f w'

/-! Batch s is cut into steps j < m by part: step j holds the inputs x with part s w x = j. -/
variable (part : ℕ → W → X → ℕ)
def sub (s j : ℕ) (w : W) : Finset X := (C.ask s w).filter fun x => part s w x = j
def done (s j : ℕ) (w : W) : Finset X := (C.ask s w).filter fun x => part s w x < j

theorem amp_succ (s : ℕ) : (fun b : W × DB X Y => amp (fun H => C.state H (s + 1)) b.1 b.2) = onFst (C.stage (s + 1))
    (onSnd (fun w => bat (C.ask s w) (C.u s w)) fun b => amp (fun H => C.state H s) b.1 b.2) := by
  funext b
  refine (amp_stage _ _ _ _).trans ?_
  simp only [amp_batch (C.ask s) (C.chi s) fun H => C.state H s]; rfl
omit [Nonempty Y] [Fintype W] in
theorem entries_bat {A : Finset X} {u : X → Matrix (Option Y) (Option Y) ℂ} {Γ Γ' : DB X Y} (h : bat A u Γ Γ' ≠ 0) :
    (univ.filter fun x => Γ x ≠ none).card ≤ (univ.filter fun x => Γ' x ≠ none).card + A.card := by
  refine (Finset.card_le_card fun x k => ?_).trans (Finset.card_union_le _ _)
  by_cases m : x ∈ A
  · exact mem_union_right _ m
  · exact mem_union_left _ (by simpa [← bat_off h x m] using k)

theorem con_u (s : ℕ) (w : W) (A : Finset X) : Con (bat A (C.u s w)) := con_bat fun x _ => (C.u_good s w x).con
omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem weight_le {K : Type} {V : Matrix W W ℂ} (c : Con V) (key : W → K) (k : ∀ w w', V w w' ≠ 0 → key w = key w')
    (g : K → ℝ) (g0 : ∀ w, 0 ≤ g (key w)) (v : W → ℂ) :
    ∑ w, g (key w) * ‖(V *ᵥ v) w‖ ^ 2 ≤ ∑ w, g (key w) * ‖v w‖ ^ 2 := by
  have fib : ∀ u : W → ℂ, ∑ w, g (key w) * ‖u w‖ ^ 2
      = ∑ a ∈ univ.image key, g a * nm (cut (fun w => key w = a) u) ^ 2 := fun u => by
    simp only [cut_sq, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single_of_mem (key w) (mem_image_of_mem _ (mem_univ w)) fun a _ ne => if_neg (Ne.symm ne), if_pos rfl]
  rw [fib, fib]
  refine Finset.sum_le_sum fun a m => ?_
  obtain ⟨w0, -, rfl⟩ := mem_image.1 m
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nm_nonneg _) (le_trans (le_of_eq ?_) (c _)) 2) (g0 _)
  congr 1
  funext w
  simp only [cut, mulVec, dotProduct]
  split_ifs with e
  · refine Finset.sum_congr rfl fun w' _ => ?_
    by_cases z : V w w' = 0
    · simp [z]
    · rw [if_pos ((k _ _ z).symm.trans e)]
  · refine (Finset.sum_eq_zero fun w' _ => ?_).symm
    by_cases z : V w w' = 0
    · simp [z]
    · rw [if_neg fun e' => e ((k _ _ z).trans e'), mul_zero]

end Core

end DepthBound
