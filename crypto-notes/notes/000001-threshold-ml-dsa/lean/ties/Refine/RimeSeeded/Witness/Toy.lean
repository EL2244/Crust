import Refine.Rime.Witness.Toy
import Rime.Estimates.Model.Rows
/-! # Rows at which toy functions give a whole honest run with keys from seeds -/
namespace Rime.Tie.Seeded.Witness
open Common Finset Rime.Lemmas.Sampler Rime.Tie.Witness Rime.Tie.Witness.Whole

/-- The bytes of F that make a Gaussian sample zero. -/
abbrev quiet : Strings := fun c => pieceByte (.gauss 0 0) c
/-- What a run needs of a row: what the masked form needs, and noise of zero for each estimate. -/
structure Toy (ρ : Estimates.Row) (a b : ℤ) (w v : ℕ) : Prop extends Whole.Toy ρ.toRow a b w v where
  noise : ∀ i j, ∀ u ∈ ρ.noise i j, Estimates.noiseOf u quiet = some 0
theorem zero_at (a b : ℕ) (v₁ v₂ : ℕ × ℕ) (all : (fun x y => (List.range 44).all fun g => value (fun p => decide (352 ≤ p ∧ p < 5440)) x y g =
    (if g < 20 then 0 else 0, false)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) = true) : gaussianSample v₁ v₂ (fun c => pieceByte (.gauss a b) c) = some 0 :=
  sample_const _ _ _ (fun p => decide (352 ≤ p ∧ p < 5440)) 0 0 (fun i hi => funext fun p => by
    have : ∀ c < 8, (255 : Fin 256).val.testBit c = true := by decide
    by_cases h : p < 5440
    · rw [Strings.bit, dif_pos ⟨hi, h⟩, pieceByte, if_neg nofun]; split
      · rename_i c; dsimp only at c; rw [decide_eq_false (by omega)]; exact Nat.zero_testBit _
      · rename_i c; dsimp only at c; rw [this _ (Nat.mod_lt _ (by decide)), decide_eq_true (by omega)]
    · rw [Strings.bit, dif_neg fun c => h c.2, decide_eq_false (by omega)]) all
/-- The rows of the runs: 2 of 3 with stock pieces, 3 of 5 with estimates of pairs, and 4 of 5 with the party's own estimate. -/
abbrev rowStock : Estimates.Row := ⟨rowFew 6, 0, 0, 0, 0, none⟩
abbrev rowPairs : Estimates.Row :=
  ⟨⟨3, 5, .gauss 47899 1990, 10, 150200000, 21618, 172340000000, 456400000, 34, -41025384416, 9⟩, 213, 144, 133067, 50051, none⟩
abbrev rowOwn : Estimates.Row :=
  ⟨⟨4, 5, .gauss 25508 1075, 20, 121200000, 22520, 16848000000, 47900000, 34, -40745720020, 7⟩, 0, 0, 0, 0, some (213, 143, 53469)⟩
theorem check_zero (ρ : Row) (h : ρ = rowPairs.toRow ∨ ρ = rowOwn.toRow) : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off 0 = true := by
  have g (m : Fin 256) : gram 0 m = 0 := by simp [gram, times, part, conj]
  have step (s : ℤ) (k : ℕ) : mgfStep (.ofFn fun _ => 0, s, true) k = (.ofFn fun _ => 0, s + (k - 1 : ℤ), true) := by
    have m : mirror (.ofFn fun _ => 0) = .ofFn fun _ => 0 := by ext; simp [mirror]
    have sq : squared (.ofFn fun _ => 0) = .ofFn fun _ => 0 := by ext; simp [squared, times]
    simp [mgfStep, m, sq]
  have all (l : List ℕ) (s : ℤ) : l.foldl mgfStep (.ofFn fun _ => 0, s, true) = (.ofFn fun _ => 0, s + (l.map fun k : ℕ => (k - 1 : ℤ)).sum, true) := by
    induction l generalizing s with
    | nil => simp
    | cons k l ih => rw [List.foldl_cons, step, ih, List.map_cons, List.sum_cons, add_assoc]
  simp only [keyCheck, g, zero_mul, Int.zero_ediv, spread, logMgf, Fin.getElem_fin, Vector.getElem_ofFn, mul_zero, all]
  rcases h with rfl | rfl <;> simp <;> decide
theorem toyStock : Toy rowStock (-162642) (-28916) 8323128 1600 := ⟨toyFew 6, fun i j u h => by simp [Estimates.Row.noise] at h⟩
theorem basePairs : Whole.Toy rowPairs.toRow (-133322) (-23531) 8319036 1568 where
  pos := by decide
  small := by decide
  draw := zero_at 47899 1990 (47899, 256) (1990, 256) (by decide +kernel)
  check := check_zero _ (.inl rfl)
  nonce := sample_const (32 * 150200000, 1) (150200000, 1) _ _ _ _ ones (by decide +kernel)
  coins := by decide +kernel
  opened := opened_const 3 _ _ (by decide +kernel)
  cell := by decide +kernel
  low := by decide
  short := by rintro _ (rfl | rfl | rfl) <;> decide +kernel
theorem baseOwn : Whole.Toy rowOwn.toRow (-120778) (-20843) 8298576 1408 where
  pos := by decide
  small := by decide
  draw := zero_at 25508 1075 (25508, 256) (1075, 256) (by decide +kernel)
  check := check_zero _ (.inr rfl)
  nonce := sample_const (32 * 121200000, 1) (121200000, 1) _ _ _ _ ones (by decide +kernel)
  coins := by decide +kernel
  opened := opened_const 4 _ _ (by decide +kernel)
  cell := by decide +kernel
  low := by decide
  short := by rintro _ (rfl | rfl | rfl) <;> decide +kernel
theorem noise_at (u : ℕ × ℕ) (h : u = (213, 144) ∨ u = (213, 143)) : Estimates.noiseOf u quiet = some 0 := by
  unfold Estimates.noiseOf
  exact zero_at 0 0 _ _ (by rcases h with rfl | rfl <;> decide +kernel)
theorem toyPairs : Toy rowPairs (-133322) (-23531) 8319036 1568 := ⟨basePairs, fun i j u h => noise_at u (.inl (by
  unfold Estimates.Row.noise at h; split at h <;> simp_all))⟩
theorem toyOwn : Toy rowOwn (-120778) (-20843) 8298576 1408 := ⟨baseOwn, fun i j u h => noise_at u (.inr (by
  unfold Estimates.Row.noise at h; split at h <;> simp_all))⟩
end Rime.Tie.Seeded.Witness
