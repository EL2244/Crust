import ExactSeeds.Proof.ValuesTools
import Common.Tools.StatDist
/-! # The finer view: its two bounds, and leaks as functions of it -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common
open scoped BigOperators ENNReal

section Wide
variable {B : ℕ} (A : Mat) {D : Tops → Vec 6 (Finset ℤ)}
theorem le_wide (hD : ∀ a k, #(D a k) ≤ B) :
    max (statDist (finerLaw D (realDraw A)) (finerLaw D middleDraw))
      ((finerLaw D (realDraw A)).toOuterMeasure {v | 200 < #{k | v.2.2.2 k ≠ none}}).toReal ≤ wide B A := by
  unfold wide
  refine le_ciSup_of_le ⟨1, ?_⟩ (⟨D, hD⟩ : {D : Tops → Vec 6 (Finset ℤ) // ∀ a k, #(D a k) ≤ B}) le_rfl
  rintro _ ⟨E, rfl⟩
  exact max_le (statDist_le_one _ _) (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using event_le_one _ _))
/-- The finer views of the real and the middle run lie within the bound. -/
theorem dist_le_wide (hD : ∀ a k, #(D a k) ≤ B) :
    statDist (finerLaw D (realDraw A)) (finerLaw D middleDraw) ≤ wide B A := (le_max_left _ _).trans (le_wide A hD)
/-- More than 200 masks show with a chance of at most the bound. -/
theorem many_le_wide (hD : ∀ a k, #(D a k) ≤ B) :
    ((finerLaw D (realDraw A)).toOuterMeasure {v | 200 < #{k | v.2.2.2 k ≠ none}}).toReal ≤ wide B A :=
  (le_max_right _ _).trans (le_wide A hD)
theorem wide_nonneg (B : ℕ) (A : Mat) : 0 ≤ wide B A :=
  (statDist_nonneg _ _).trans (dist_le_wide A (D := fun _ _ => ∅) fun _ _ => Nat.zero_le _)
theorem mean_finerLaw (D : Tops → Vec 6 (Finset ℤ)) (draw : PMF (Vec 5 ℤ × Vec 6 Fq)) (ψ : Finer → ℝ≥0∞) :
    mean (finerLaw D draw) ψ = mean draw fun x => mean (unif Gate) fun m => ψ (finer D x m) := by
  simp only [finerLaw, mean_bind', mean_pure']
theorem mean_realDraw (φ : Vec 5 ℤ × Vec 6 Fq → ℝ≥0∞) :
    mean (realDraw A) φ = mean (nonce 5) fun y => φ (y, A.app (modq y)) := mean_map' _ _ _
theorem mean_middle_parts (φ : Vec 5 ℤ × Vec 6 Fq → ℝ≥0∞) :
    mean middleDraw φ = mean (nonce 5) fun y => mean (unif (Vec 6 Fq)) fun w => φ (y, w) := by
  simp only [middleDraw, mean_bind', mean_pure']
/-- A test on the finer view has a real mean of at most its middle mean and the bound. -/
theorem real_le_middle (hD : ∀ a k, #(D a k) ≤ B) {ψ : Finer → ℝ≥0∞} (h : ∀ v, ψ v ≤ 1) :
    mean (finerLaw D (realDraw A)) ψ ≤ mean (finerLaw D middleDraw) ψ + .ofReal (wide B A) :=
  (mean_le_add_excess _ _ h).trans (add_le_add le_rfl (excess_le_ofReal (dist_le_wide A hD)))
theorem middle_le_real (hD : ∀ a k, #(D a k) ≤ B) {ψ : Finer → ℝ≥0∞} (h : ∀ v, ψ v ≤ 1) :
    mean (finerLaw D middleDraw) ψ ≤ mean (finerLaw D (realDraw A)) ψ + .ofReal (wide B A) :=
  (mean_le_add_excess _ _ h).trans (add_le_add le_rfl (excess_le_ofReal (statDist_comm _ _ ▸ dist_le_wide A hD)))
/-- The chance that more than 200 masks show, as a mean. -/
theorem mean_many_le (hD : ∀ a k, #(D a k) ≤ B) :
    mean (finerLaw D (realDraw A)) (fun v => ind (200 < #{k | v.2.2.2 k ≠ none})) ≤ .ofReal (wide B A) := by
  rw [mean_ind, ← ENNReal.ofReal_toReal (event_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (many_le_wide A hD)
end Wide

/-! ## Leaks from the finer view -/

/-- The distance from the cut, read off `κ`. -/
def distAt (x : ℤ) : ℤ := if x < G / 2 then x else x - G
/-- The kind of a value, read off `κ`. -/
def kindAt (x : ℤ) : Kind :=
  if x = -1 then .lone else if -509 ≤ distAt x ∧ distAt x ≤ 511 then .live
  else if -512 ≤ distAt x ∧ distAt x ≤ -510 then .edge else .far
theorem distW_eq (w : Fq) : distW w = distAt (kappa w) := rfl
theorem kindW_eq (w : Fq) : kindW w = kindAt (kappa w) := by
  simp only [kindW, kindAt, both_lone]; rfl
theorem kindAt_far {x : ℤ} (h1 : 512 ≤ x) (h2 : x ≤ G - 513) : kindAt x = .far := by
  have : 512 ≤ distAt x ∨ distAt x ≤ -513 := by unfold distAt; split_ifs <;> omega
  unfold kindAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem leakAt_far (a e : ℤ) : leakAt .far a e = (.far, 0) := rfl
/-- The leak of the low part under the shift `e`, read off a finer view. -/
def finerW (v : Finer) (e : Vec 6 ℤ) : Leak 6 := fun k =>
  (v.2.2.2 k).elim (.far, 0) fun m => leakAt (kindAt (v.2.2.1 k - m.val)) (distAt (v.2.2.1 k - m.val)) (e k)
/-- The leak of the nonce under the shift `e`, read off a finer view. -/
def finerY (v : Finer) (e : Vec 5 ℤ) : Leak 5 := fun i =>
  (v.1 i).elim (.far, 0) fun y => leakAt (kindY y) (distY y) (e i)
variable (D : Tops → Vec 6 (Finset ℤ)) (x : Vec 5 ℤ × Vec 6 Fq) (m : Gate)
theorem finer_tops : (finer D x m).2.1 = tops x.2 := rfl
theorem finerW_finer (e : Vec 6 ℤ) : finerW (finer D x m) e = leakW x.2 e := by
  funext k
  simp only [finerW, finer, leakW, kindW_eq, distW_eq]
  split_ifs with h
  · simp only [Option.elim_some, add_sub_cancel_right]
  · have := (m k).2
    rw [not_or, not_not] at h
    rw [kindAt_far (by omega) (by omega)]; rfl
theorem finerY_finer (e : Vec 5 ℤ) : finerY (finer D x m) e = leakY x.1 e := by
  funext i
  simp only [finerY, finer, leakY]
  split_ifs with h
  · rw [h]; rfl
  · rfl
/-- A test on the high bits and on leaks under shifts that the high bits pick has a real mean of at most its middle mean
and the bound. -/
theorem leaks_real_le (B : ℕ) (A : Mat) (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ) {φ : Tops → Leak 6 → Leak 5 → ℝ≥0∞}
    (h : ∀ a l l', φ a l l' ≤ 1) :
    mean (realDraw A) (fun x => φ (tops x.2) (leakW x.2 (eW (tops x.2))) (leakY x.1 (eY (tops x.2)))) ≤
      mean middleDraw (fun x => φ (tops x.2) (leakW x.2 (eW (tops x.2))) (leakY x.1 (eY (tops x.2)))) +
        .ofReal (wide B A) := by
  have := real_le_middle A (B := B) (D := fun _ _ => ∅) (fun _ _ => Nat.zero_le _)
    (ψ := fun v => φ v.2.1 (finerW v (eW v.2.1)) (finerY v (eY v.2.1))) fun v => h _ _ _
  simpa only [mean_finerLaw, finer_tops, finerW_finer, finerY_finer, mean_const] using this
end ExactSeeds.Proof
