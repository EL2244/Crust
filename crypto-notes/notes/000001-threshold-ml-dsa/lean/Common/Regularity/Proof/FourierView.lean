import Common.Regularity.Proof.FourierCount

/-! # Sums over views

A view fixes one piece for each coefficient of y and of w. So a sum of a test over nonces is a sum over views, in which
each view counts the nonces in its product of pieces. -/

noncomputable section
namespace Common.Regularity.Chars
open Finset
open scoped BigOperators

variable {F I K κ β γ : Type} [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The view over any types of values and places. -/
def viewOf (cell : F → κ) (f : (K → κ) → I → F → β) (g : (K → κ) → K → F → γ) (y : I → F) (w : K → F) :
    (K → κ) × (I → β) × (K → γ) :=
  (fun k => cell (w k), fun i => f (fun k => cell (w k)) i (y i), fun k => g (fun k => cell (w k)) k (w k))
/-- The values of coefficient i of y that fit the view x. -/
def pieceY (Y : Finset F) (f : (K → κ) → I → F → β) (x : (K → κ) × (I → β) × (K → γ)) (i : I) : Finset F :=
  {s ∈ Y | f x.1 i s = x.2.1 i}
/-- The values of coefficient k of w that fit the view x. -/
def pieceW (cell : F → κ) (g : (K → κ) → K → F → γ) (x : (K → κ) × (I → β) × (K → γ)) (k : K) : Finset F :=
  {s ∈ ({w | cell w = x.1 k} : Finset F) | g x.1 k s = x.2.2 k}

variable (Y : Finset F) (cell : F → κ) (f : (K → κ) → I → F → β) (g : (K → κ) → K → F → γ)

omit [DecidableEq F] [Fintype K] [DecidableEq K] [Fintype κ] [Fintype β] [Fintype γ] in
theorem view_eq_iff (y : I → F) (w : K → F) (x : (K → κ) × (I → β) × (K → γ)) :
    (y ∈ Fintype.piFinset (fun _ => Y) ∧ viewOf cell f g y w = x) ↔
      y ∈ Fintype.piFinset (pieceY Y f x) ∧ ∀ k, w k ∈ pieceW cell g x k := by
  obtain ⟨a, b, c⟩ := x
  simp only [Fintype.mem_piFinset, viewOf, pieceY, pieceW, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, rfl, rfl, rfl⟩
    exact ⟨fun i => ⟨hy i, rfl⟩, fun k => ⟨rfl, rfl⟩⟩
  · rintro ⟨hy, hw⟩
    obtain rfl : (fun k => cell (w k)) = a := funext fun k => (hw k).1
    exact ⟨fun i => (hy i).1, rfl, funext fun i => (hy i).2, funext fun k => (hw k).2⟩

theorem sum_view (D : (K → κ) × (I → β) × (K → γ) → ℝ) (w : (I → F) → K → F) :
    ∑ y ∈ Fintype.piFinset fun _ => Y, D (viewOf cell f g y (w y)) =
      ∑ x, D x * #{y ∈ Fintype.piFinset (pieceY Y f x) | ∀ k, w y k ∈ pieceW cell g x k} := by
  rw [← sum_fiberwise' _ (fun y => viewOf cell f g y (w y)) D]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext y
  simp only [mem_filter]
  exact view_eq_iff Y cell f g y (w y) x

/-- The share of a view when w is uniform, times the number of nonces. -/
def share (x : (K → κ) × (I → β) × (K → γ)) : ℝ :=
  (∏ k, (#(pieceW cell g x k) / Fintype.card F : ℝ)) * ∏ i, (#(pieceY Y f x i) : ℝ)

theorem sum_flat (D : (K → κ) × (I → β) × (K → γ) → ℝ) :
    ∑ y ∈ Fintype.piFinset fun _ => Y, 𝔼 w, D (viewOf cell f g y w) = ∑ x, D x * share Y cell f g x := by
  rw [← expect_sum_comm, expect_eq_sum_div_card]
  simp only [fun w => sum_view Y cell f g D fun _ => w]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  have one : ∀ w : K → F, (#{y ∈ Fintype.piFinset (pieceY Y f x) | ∀ k, w k ∈ pieceW cell g x k} : ℝ) =
      if w ∈ Fintype.piFinset (pieceW cell g x) then ∏ i, (#(pieceY Y f x i) : ℝ) else 0 := by
    intro w
    rw [filter_const]
    simp only [Fintype.mem_piFinset]
    split_ifs <;> simp
  rw [← mul_sum, mul_div_assoc, share]
  simp only [one, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Fintype.card_piFinset, card_univ,
    Fintype.card_fun, Nat.cast_prod, Nat.cast_pow, prod_div_distrib, prod_const]
  rw [div_mul_eq_mul_div]

/-- With w uniform, only the sizes of the pieces count. -/
theorem flat_congr {f' : (K → κ) → I → F → β} {g' : (K → κ) → K → F → γ} (D : (K → κ) × (I → β) × (K → γ) → ℝ)
    (hf : ∀ a i b, #{s ∈ Y | f a i s = b} = #{s ∈ Y | f' a i s = b})
    (hg : ∀ a k c, #{s ∈ ({w | cell w = a k} : Finset F) | g a k s = c} =
      #{s ∈ ({w | cell w = a k} : Finset F) | g' a k s = c}) :
    (𝔼 y ∈ Fintype.piFinset fun _ => Y, 𝔼 w, D (viewOf cell f g y w)) =
      𝔼 y ∈ Fintype.piFinset fun _ => Y, 𝔼 w, D (viewOf cell f' g' y w) := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card (Fintype.piFinset fun _ => Y), sum_flat, sum_flat]
  simp only [share, pieceY, pieceW, hf, hg]

omit [DecidableEq F] [DecidableEq κ] [DecidableEq β] [DecidableEq γ] [Fintype F] in
/-- A sum over views of products over places is a sum over cells of products of sums over marks. -/
theorem sum_views (p : (K → κ) → K → γ → ℝ) (r : (K → κ) → I → β → ℝ) :
    ∑ x : (K → κ) × (I → β) × (K → γ), (∏ k, p x.1 k (x.2.2 k)) * ∏ i, r x.1 i (x.2.1 i) =
      ∑ a, (∏ k, ∑ c, p a k c) * ∏ i, ∑ b, r a i b := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, prod_univ_sum, prod_univ_sum, Fintype.piFinset_univ, Fintype.piFinset_univ, sum_comm,
    sum_mul_sum]

omit [DecidableEq F] in
/-- The shares of the cells add up to one at each place. -/
theorem sum_cells [Nonempty F] (p : K → ℝ) :
    ∑ a : K → κ, ∏ k, (#({w | cell w = a k} : Finset F) * p k / Fintype.card F : ℝ) = ∏ k, p k := by
  have h := prod_univ_sum (fun _ : K => (univ : Finset κ))
    fun k j => (#({w | cell w = j} : Finset F) * p k / Fintype.card F : ℝ)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  refine prod_congr rfl fun k _ => ?_
  have hc : (Fintype.card F : ℝ) ≠ 0 := by simp
  rw [← sum_div, ← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ,
    mul_div_cancel_left₀ _ hc]

end Common.Regularity.Chars
