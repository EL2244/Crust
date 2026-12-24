import LastingTransfers.Statement
import Common.Tools.Mean
/-! # Chances as means, combinations as linear maps, and the test of a tree through its gap -/
noncomputable section
namespace LastingTransfers
open Classical Common
open scoped ENNReal

theorem chance_eq {α : Type} (p : PMF α) (E : α → Prop) : chance p E = mean p fun a => ind (E a) := (mean_ind p E).symm
theorem chance_mono {α : Type} (p : PMF α) {E E' : α → Prop} (h : ∀ a, E a → E' a) : chance p E ≤ chance p E' := by
  rw [chance_eq, chance_eq]; exact mean_ind_mono p fun a _ => h a
theorem chance_unif {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    chance (unif α) E = (Finset.univ.filter E).card / (Fintype.card α : ℝ≥0∞) := by
  rw [chance_eq, mean_unif]; simp [ind, Finset.sum_boole]
theorem chance_true {α : Type} (p : PMF α) {E : α → Prop} (h : ∀ a, E a) : chance p E = 1 := by
  rw [chance_eq]; simp [ind_pos (h _)]
theorem chance_false {α : Type} (p : PMF α) {E : α → Prop} (h : ∀ a, ¬ E a) : chance p E = 0 := by
  rw [chance_eq]; simp [ind_neg (h _)]
theorem share_le {m : ℕ} {D : Fin m → Type} [∀ t, Fintype (D t)] [∀ t, Nonempty (D t)] {E : Set (Key D)} {k : ℕ}
    (h : E.encard ≤ k) : share E ≤ k / (Fintype.card (Key D) : ℝ≥0∞) := by
  rw [share, chance_eq]; exact mean_unif_set E k h

variable {F K V W W' B : Type} [Field F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] [AddCommGroup W'] [Module F W'] [Fintype B] {m s : ℕ} (ω : Fin s → B → F)

theorem comb_add (v v' : B ⊕ Fin s → W) (r) : comb ω (fun p => v p + v' p) r = comb ω v r + comb ω v' r := by
  simp only [comb, smul_add, Finset.sum_add_distrib]; abel
theorem comb_sub (v v' : B ⊕ Fin s → W) (r) : comb ω (fun p => v p - v' p) r = comb ω v r - comb ω v' r := by
  simp only [comb, smul_sub, Finset.sum_sub_distrib]; abel
theorem comb_map (f : W →ₗ[F] W') (v : B ⊕ Fin s → W) (r) : comb ω (fun p => f (v p)) r = f (comb ω v r) := by
  simp only [comb, map_add, map_sum, map_smul]
theorem comb_smul (x : B ⊕ Fin s → F) (d : W) (r) : comb ω (fun p => x p • d) r = comb ω x r • d := by
  simp only [comb, add_smul, Finset.sum_smul, smul_assoc]

namespace Tree
variable (T : Tree F K V B s) (y : Fin s → V) (τ : Fin s → K)
theorem comb_key (d : K) (r) : comb ω (T.key d) r = comb ω T.M r - comb ω T.x r • d := by
  rw [← comb_smul, ← comb_sub]; rfl
/-- A tree passes if the digit times the gap is a value in the view, row by row. -/
theorem passes_iff (d : K) : T.Passes ω y τ d ↔ ∀ r, T.gap ω y r • d = τ r - comb ω T.M r := by
  refine forall_congr' fun r => ?_
  rw [comb_key, gap, sub_smul]
  constructor <;> intro h
  · rw [h]; abel
  · rw [eq_sub_iff_add_eq] at h; rw [← h]; abel
theorem fits_iff : T.Fits ω y ↔ ∀ r, T.gap ω y r = 0 := forall_congr' fun r => by rw [gap, sub_eq_zero, eq_comm]
theorem eq_digit (h : ¬ T.Fits ω y) {d : K} (hd : T.Passes ω y τ d) : d = T.digit ω y τ := by
  have hr : ∃ r, T.gap ω y r ≠ 0 := by rw [fits_iff] at h; exact not_forall.1 h
  rw [digit, dif_pos hr, ← (T.passes_iff ω y τ d).1 hd, inv_smul_smul₀ hr.choose_spec]
theorem Encodes.fits {T : Tree F K V B s} {v : B ⊕ Fin s → V} (h : T.Encodes v) : T.Fits ω (comb ω v) := fun r => by
  rw [← comb_map]; exact congrArg (comb ω · r) (funext h)
end Tree

end LastingTransfers
