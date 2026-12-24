import LowerBounds.Looks.Proof.JohnsonDefs
/-! # Raising and lowering: each eigenspace has at least the dimension `d_j` -/
noncomputable section
namespace LowerBounds.Looks
open Finset Module

variable {N T : ℕ}

/-- Raising: the sum over the sets with one member less. -/
def up : (Finset (Fin N) → ℝ) →ₗ[ℝ] Finset (Fin N) → ℝ where
  toFun f X := ∑ x ∈ X, f (X.erase x)
  map_add' f g := by ext X; simp [sum_add_distrib]
  map_smul' c f := by ext X; simp [mul_sum]

/-- Lowering: the sum over the sets with one member more. -/
def down : (Finset (Fin N) → ℝ) →ₗ[ℝ] Finset (Fin N) → ℝ where
  toFun f X := ∑ y ∈ Xᶜ, f (insert y X)
  map_add' f g := by ext X; simp [sum_add_distrib]
  map_smul' c f := by ext X; simp [mul_sum]

theorem up_apply (f : Finset (Fin N) → ℝ) (X : Finset (Fin N)) : up f X = ∑ x ∈ X, f (X.erase x) := rfl

theorem down_apply (f : Finset (Fin N) → ℝ) (X : Finset (Fin N)) : down f X = ∑ y ∈ Xᶜ, f (insert y X) := rfl

theorem down_up (f : Finset (Fin N) → ℝ) (X : Finset (Fin N)) : down (up f) X = swaps f X + (N - #X) * f X := by
  have c : (#Xᶜ : ℝ) = N - #X := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub ((card_le_univ X).trans (Fintype.card_fin N).le)]
  rw [down_apply, swaps, sum_comm, ← c, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  have hy := mem_compl.1 hy
  rw [up_apply, sum_insert hy, erase_insert hy, add_comm]
  congr 1
  exact sum_congr rfl fun x hx => by rw [erase_insert_of_ne (by rintro rfl; exact hy hx)]

theorem up_down (f : Finset (Fin N) → ℝ) (X : Finset (Fin N)) : up (down f) X = swaps f X + #X * f X := by
  rw [up_apply, swaps, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [down_apply, compl_erase, sum_insert (by simpa using hx), insert_erase hx, add_comm]

theorem down_pow {j : ℕ} {v : Finset (Fin N) → ℝ} (hv : ∀ X, #X + 1 = j → down v X = 0) (r : ℕ) :
    ∀ X, #X = j + r → down ((up ^ (r + 1)) v) X = (r + 1) * (N - 2 * j - r) * (up ^ r) v X := by
  induction r with
  | zero =>
    intro X hX
    have : up (down v) X = 0 := sum_eq_zero fun x hx => hv _ (by rw [card_erase_add_one hx]; simpa using hX)
    rw [up_down] at this
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, down_up, hX] at this ⊢
    push_cast at this ⊢
    linarith
  | succ r ih =>
    intro X hX
    have : up (down ((up ^ (r + 1)) v)) X = (r + 1) * (N - 2 * j - r) * (up ^ (r + 1)) v X := by
      rw [up_apply, pow_succ', Module.End.mul_apply, up_apply, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [← ih _ (by have := card_erase_add_one hx; omega), pow_succ', Module.End.mul_apply]
    rw [up_down] at this
    rw [pow_succ' up (r + 1), Module.End.mul_apply, down_up, hX] at *
    push_cast at this ⊢
    linarith

theorem pow_zero_of {j : ℕ} {v : Finset (Fin N) → ℝ} (hv : ∀ X, #X + 1 = j → down v X = 0) (r : ℕ) (hr : 2 * j + r ≤ N)
    (h : ∀ X, #X = j + r → (up ^ r) v X = 0) : ∀ X, #X = j → v X = 0 := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    refine ih (by omega) fun X hX => ?_
    have a := down_pow hv r X hX
    rw [down_apply, sum_eq_zero fun y hy => h _ (by rw [card_insert_of_notMem (mem_compl.1 hy)]; omega)] at a
    have : (0 : ℝ) < N - 2 * j - r := by
      have : ((2 * j + (r + 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast hr
      push_cast at this
      linarith
    exact (mul_eq_zero.1 a.symm).resolve_left (by positivity)

/-- A function of the sets of `j`, taken as 0 on all other sets. -/
def spread (N j : ℕ) : (Sets N j → ℝ) →ₗ[ℝ] Finset (Fin N) → ℝ where
  toFun v X := if h : #X = j then v ⟨X, h⟩ else 0
  map_add' f g := by ext X; by_cases h : #X = j <;> simp [h]
  map_smul' c f := by ext X; by_cases h : #X = j <;> simp [h]

theorem dim_le (hT : 1 ≤ T) (hN : T ≤ N) {j : ℕ} (hj : j ∈ orders N T) : dim N j ≤ finrank ℝ (space N T j) := by
  have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
  let L : (Sets N j → ℝ) →ₗ[ℝ] {X : Finset (Fin N) // #X + 1 = j} → ℝ := LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ down ∘ₗ spread N j
  let R : (Sets N j → ℝ) →ₗ[ℝ] Vec N T :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ (up ^ (T - 1 - j)) ∘ₗ spread N j
  have hR : ∀ v U, R v U = (up ^ (T - 1 - j)) (spread N j v) U.1 := fun _ _ => rfl
  have hL : ∀ v ∈ LinearMap.ker L, ∀ X, #X + 1 = j → down (spread N j v) X = 0 := fun v hv X hX => congrFun hv ⟨X, hX⟩
  have mem : ∀ v ∈ LinearMap.ker L, R v ∈ space N T j := fun v hv => mem_space.2 fun U => by
    have a := down_pow (hL v hv) (T - 1 - j) U.1 (by rw [U.2]; omega)
    rw [pow_succ', Module.End.mul_apply, down_up, U.2] at a
    simp only [hR]
    rw [sum_neighbours ((up ^ (T - 1 - j)) (spread N j v)) U, theta]
    rw [Nat.cast_sub hT, Nat.cast_sub (by omega), Nat.cast_sub hT] at a
    push_cast at a
    linarith
  have inj : Function.Injective (R.restrict mem) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (funext fun X => ?_)
    have z := pow_zero_of (hL v.1 v.2) (T - 1 - j) (by omega) (fun X hX => by
      rw [← hR v.1 ⟨X, by omega⟩, show R v.1 = 0 from congrArg Subtype.val hv]; rfl) X.1 X.2
    simpa [spread, X.2] using z
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have b := LinearMap.finrank_range_add_finrank_ker L
  have c := (LinearMap.range L).finrank_le
  rw [finrank_fintype_fun_eq_card, card_sets] at b
  rw [finrank_fintype_fun_eq_card] at c
  have d : (Fintype.card {X : Finset (Fin N) // #X + 1 = j} : ℝ) = if j = 0 then 0 else N.choose (j - 1) := by
    split_ifs with h
    · simp [h]
    · rw [← card_sets]
      exact congrArg _ (Fintype.card_congr (Equiv.subtypeEquivRight fun X => by omega))
  rw [dim, ← d, ← b]
  push_cast
  have a' : (finrank ℝ (LinearMap.ker L) : ℝ) ≤ finrank ℝ (space N T j) := by exact_mod_cast a
  have c' : (finrank ℝ (LinearMap.range L) : ℝ) ≤ Fintype.card {X : Finset (Fin N) // #X + 1 = j} := by exact_mod_cast c
  linarith

end LowerBounds.Looks
