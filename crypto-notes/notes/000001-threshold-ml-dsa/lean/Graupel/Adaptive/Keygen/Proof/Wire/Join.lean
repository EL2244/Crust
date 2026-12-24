import Graupel.Adaptive.Keygen.Proof.Wire.Plan
import Graupel.Adaptive.Keygen.Proof.Wire.Costs
import Graupel.Adaptive.Keygen.Proof.All
/-! # Rounds 23 to 32 on real messages under adaptive corruption: the steps give the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Links (guesses)
open scoped ENNReal

theorem keep_mem {P : Stand} (m : P ∈ Stand.law.support) : P.keep ∧ P.point = none := by
  iterate 4 obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [(PMF.mem_support_pure_iff ..).1 m]
  exact ⟨rfl, rfl⟩
set_option exponentiation.threshold 600 in
theorem ofReal_guesses (q M : ℕ) : ENNReal.ofReal (guesses q M) =
    (128 * M / 2 ^ 256 + (q + 256 * M) ^ 2 / 2 ^ 512) + 2 * (q + 256 * M) ^ 2 / 2 ^ 512 := by
  have e : guesses q M = (128 * M / 2 ^ 256 + (q + 256 * M) ^ 2 / 2 ^ 512) + 2 * (q + 256 * M) ^ 2 / 2 ^ 512 := by unfold guesses; ring
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
theorem guesses_nonneg (q M : ℕ) : 0 ≤ guesses q M := by unfold guesses; positivity
theorem cell_le (plants : Plants) (guards : Guards) (masks : Masks) (starts : Starts) {Λ T N h loads} {E : Evaluator} {F : Primitives E}
    {c whole} {A : Adversary Λ T N F} {qH q M} (fit : Plays.Fit T N h) (u : Counted Λ T N F A qH q M) :
    parts true Keygen.Links.Plant.real (fun _ => none) (laidRun Λ T N h loads F c whole A) ≤
      .ofReal ((solo T N h F c).chance N (others N h) (wired Λ T N h loads F c whole A) + guesses q M) := by
  rw [ENNReal.ofReal_add (by exact Env.pr_nonneg ..) (guesses_nonneg ..), ofReal_guesses, ← add_assoc,
    ← starts.2 Λ T N h loads E F c whole A fit]
  refine (plants Λ T N h loads E F c whole A fit qH q M u).trans (add_le_add_left ?_ _)
  rw [starts.1 T N h, ← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun P p => mean_le _ fun a _ => mean_le _ fun b _ => ?_
  exact (guards Λ T N h loads E F c whole A fit qH q M e P a b u (keep_mem p).1 (keep_mem p).2).trans
    (add_le_add_left (masks Λ T N h loads E F c whole A fit e P (keep_mem p).1 (keep_mem p).2) _)
theorem splits_of (lays : Lays) (plants : Plants) (guards : Guards) (masks : Masks) (starts : Starts) : Splits :=
  fun Λ T N loads E F c A qH q M h1 h2 h3 u => by
  have nonneg (h : Party) : 0 ≤ (solo T N h F c).chance N (others N h) (wired Λ T N h loads F c true A) + guesses q M :=
    add_nonneg (Env.pr_nonneg ..) (guesses_nonneg ..)
  beta_reduce
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun h _ => nonneg h), ENNReal.ofReal_sum_of_nonneg fun h _ => nonneg h]
  exact (lays Λ T N loads E F c A (one_le_two.trans h1) h2 h3).trans (sum_le_sum fun h m =>
    cell_le plants guards masks starts ⟨h2, h3, (mem_filter.1 m).2⟩ u)
theorem alone_of (lays : LaysAlone) (plants : Plants) (guards : Guards) (masks : Masks) (starts : Starts) : Alone :=
  fun Λ T N loads E F c A _ _ _ _ h2 h3 u h m => (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by exact Env.pr_nonneg ..) (guesses_nonneg ..))).1
    ((lays Λ T N h loads E F c false A ⟨h2, h3, m⟩).trans (cell_le plants guards masks starts ⟨h2, h3, m⟩ u))
theorem unforgeable_of (splits : Splits) : Unforgeable := fun Λ T N loads E F c A qH q M h1 h2 h3 u ε ε0 blind right =>
  (splits Λ T N loads E F c A qH q M h1 h2 h3 u).trans (sum_le_sum fun h m => by
    have := Join.solo_le All.oneParty ⟨h1, h2, h3, (mem_filter.1 m).2⟩ blind ε0 right (within (loads := loads) (c := c) (whole := true) u) (bounded u)
    push_cast at this
    linarith)
theorem with_of (splits : Splits) {x y} (all : After.AllWith x y) : UnforgeableWith x y :=
  fun Λ T N loads E F c A qH q M h1 h2 h3 u ε ε0 blind right =>
  (splits Λ T N loads E F c A qH q M h1 h2 h3 u).trans (sum_le_sum fun h m => by
    have := Join.solo_with All.oneParty ⟨h1, h2, h3, (mem_filter.1 m).2⟩ blind ε0 right (within (loads := loads) (c := c) (whole := true) u) (bounded u) all
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
    exact (add_comm ..).trans_le ((add_le_add_right this _).trans_eq (add_assoc ..).symm))
theorem fromStandard_of (splits : Splits) : FromStandard := fun x m =>
  ⟨fun y n => with_of splits ((After.from_standard x m).1 y n), fun p pre S a b => with_of splits ((After.from_standard x m).2 p pre S a b)⟩
set_option exponentiation.threshold 600 in
theorem figures : Figures := by
  refine ⟨fun q M m => ?_, by norm_num [guesses]⟩
  have m' : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast m
  have bound (k : ℕ) (l : q ≤ 2 ^ k) : guesses q M ≤ 128 * 2 ^ 64 / 2 ^ 256 + 3 * (2 ^ k + 256 * 2 ^ 64) ^ 2 / 2 ^ 512 := by
    have : (q : ℝ) ≤ 2 ^ k := by exact_mod_cast l
    unfold guesses; gcongr
  exact ⟨fun l => (mul_le_mul_of_nonneg_left (bound 128 l) (by norm_num)).trans (by norm_num),
    fun l => (mul_le_mul_of_nonneg_left (bound 180 l) (by norm_num)).trans (by norm_num)⟩
end Graupel.Adaptive.Keygen.Wire
