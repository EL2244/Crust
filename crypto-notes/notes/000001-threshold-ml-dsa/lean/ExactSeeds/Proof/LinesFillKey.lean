import ExactSeeds.Proof.LinesFill
/-! # The distribution of the key -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset ExactSeeds.Lines
open Common hiding shown
open scoped BigOperators ENNReal

theorem mean_unif_append {γ : Type} [Fintype γ] [Nonempty γ] (m n : ℕ) (G : (Fin m → γ) → (Fin n → γ) → ℝ≥0∞) :
    (mean (unif (Fin (m + n) → γ)) fun y => G (fun i => y (i.castAdd n)) fun i => y (i.natAdd m)) =
      mean (unif (Fin m → γ)) fun a => mean (unif (Fin n → γ)) fun b => G a b := by
  rw [← mean_unif_congr (Fin.appendEquiv m n), mean_unif_prod]
  simp [Fin.appendEquiv]

/-- Two digits in `{0, 1, 2}` as one digit in `[0, 9)`. -/
def nine : Fin 3 × Fin 3 ≃ Fin (8 + 1) := finProdFinEquiv

theorem coefficient_eq (τ : Fin 3 × Fin 3) : coefficient τ = -4 + ((nine τ).val : ℤ) := by
  revert τ; decide

theorem coefficient_law : (unif (Fin 3 × Fin 3)).map coefficient = interval (-4) 8 := ext_mean fun g => by
  simp only [interval, mean_map, mean_map', coefficient_eq]
  exact mean_unif_congr nine fun v => g (-4 + (v.val : ℤ))

theorem mean_boxInt (n : ℕ) (g : Vec n ℤ → ℝ≥0∞) :
    mean (boxInt n (-4) 8) g = mean (unif (Fin (n * 256) → Fin 3 × Fin 3)) fun y => g fun i => coefficient (y i) := by
  simp only [boxInt, mean_map', coefficient_eq]
  exact (mean_unif_congr (Equiv.piCongrRight fun _ => nine) fun v => g fun i => -4 + ((v i).val : ℤ)).symm

/-- The key from the entries of a part, if none is missing. -/
def keyFrom (o : Fin (5 * 256 + 6 * 256) → Option ℤ) : Option Pair :=
  if ∀ j, o j ≠ none then some (fun i => (o (i.castAdd _)).getD 0, fun i => (o (i.natAdd _)).getD 0) else none

theorem keyOf_eq (l : List ℤ) : keyOf l = keyFrom (fill _ l) := by
  have e : (∀ j, fill (5 * 256 + 6 * 256) l j ≠ none) ↔ 2816 ≤ l.length := by
    simp only [fill, ne_eq, List.getElem?_eq_none_iff, not_le]
    exact ⟨fun h => h ⟨2815, by norm_num⟩, fun h j => by have := j.2; omega⟩
  unfold keyOf keyFrom
  by_cases h : 2816 ≤ l.length
  · rw [if_pos h, if_pos (e.2 h)]
    simp only [fill, List.getD_eq_getElem?_getD, Fin.val_castAdd, Fin.val_natAdd]
  · rw [if_neg h, if_neg (mt e.1 h)]

theorem keyFrom_cut (c : ℕ) (y : Fin (5 * 256 + 6 * 256) → ℤ) : keyFrom (cut c y) =
    if 2816 ≤ c then some (fun i => y (i.castAdd _), fun i => y (i.natAdd _)) else none := by
  unfold keyFrom
  by_cases h : 2816 ≤ c
  · have e : ∀ j, cut c y j = some (y j) := fun j => if_pos (by have := j.2; omega)
    simp only [e, if_pos h, Option.getD_some, ne_eq, reduceCtorEq, not_false_eq_true, implies_true, if_true]
  · rw [if_neg h, if_neg]
    exact fun a => a ⟨2815, by norm_num⟩ (if_neg (by show ¬ 2815 < c; omega))

/-- Uniform coefficients at a fixed set of places give a key with the standard's distribution. -/
theorem mean_keyOf {n : ℕ} (K : Fin n → Prop) (g : Option Pair → ℝ≥0∞) :
    (mean (unif (Fin n → Fin 3 × Fin 3)) fun τ => g (keyOf (marked K fun i => coefficient (τ i)))) =
      mean Stock.key fun key => g (if 2816 ≤ #{i | K i} then some key else none) := by
  simp only [keyOf_eq]
  rw [mean_marked coefficient n K _ fun o => g (keyFrom o)]
  simp only [keyFrom_cut, Stock.key, mean_bind', mean_pure', mean_boxInt]
  exact mean_unif_append (5 * 256) (6 * 256) fun a b =>
    g (if 2816 ≤ #{i | K i} then some (fun i => coefficient (a i), fun i => coefficient (b i)) else none)

theorem keyLaw : KeyLaw := fun n n' W => ext_mean fun g => by
  simp only [mean_bind', mean_pure', keptList_eq, id]
  let r (s : Fin n → Fp) (i : Fin n) := shown 0 ((s i).val + 3)
  let F (τ : Fin n → Fin 3 × Fin 3) (D : Fin n' → Fq) (s : Fin n → Fp) :=
    g (D, r s, keyOf (marked (fun i => r s i ≠ none) fun i => coefficient (τ i)))
  have e1 : ∀ τ D, (mean (unif (Fin n → Fp)) fun ξ' => F τ D fun i => (coefficient (τ i) : Fp) + 4 - ξ' i) =
      mean (unif (Fin n → Fp)) (F τ D) := fun τ D =>
    mean_unif_equiv (Equiv.subLeft fun i => (coefficient (τ i) : Fp) + 4) (F τ D)
  have e2 : ∀ τ, (mean (unif (Fin n' → Fq)) fun ξ => mean (unif (Fin n → Fp)) (F τ (W (fun i => coefficient (τ i)) - ξ))) =
      mean (unif (Fin n' → Fq)) fun D => mean (unif (Fin n → Fp)) (F τ D) := fun τ =>
    mean_unif_equiv (Equiv.subLeft (W fun i => coefficient (τ i))) fun D => mean (unif (Fin n → Fp)) (F τ D)
  show (mean _ fun τ => mean _ fun ξ => mean _ fun ξ' : Fin n → Fp =>
    F τ (W (fun i => coefficient (τ i)) - ξ) fun i => (coefficient (τ i) : Fp) + 4 - ξ' i) = _
  simp only [e1, e2]
  rw [mean_comm]
  refine congrArg _ (funext fun D => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun s => ?_)
  rw [show (mean (unif (Fin n → Fin 3 × Fin 3)) fun τ => F τ D s) = _ from
    mean_keyOf (fun i => r s i ≠ none) fun o => g (D, r s, o)]
  refine congrArg _ (funext fun key => ?_)
  congr
end ExactSeeds.Proof
