import Common.Regularity.Proof.Fourier
/-! # Pieces with one window for each coefficient

Common.Regularity.pieces takes the nonce uniform on a power of one set, and reads the cells of the commitment through one
map. Here each coefficient of the nonce has its own set, and each coefficient of the commitment its own map to cells.
The proof is the same: a view fixes one piece for each coefficient, the count of nonces in a view differs from its
share by the Fourier sum, and the envelopes bound each term. -/
noncomputable section
namespace Nunatak.Band.Dealer
open Finset Common Common.Regularity Common.Regularity.Chars
open scoped BigOperators

namespace Gen

variable {F I K κ β γ : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype K]
  [DecidableEq K] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The view, with one map to cells for each place of `w`. -/
def viewG (cell : K → F → κ) (f : (K → κ) → I → F → β) (g : (K → κ) → K → F → γ) (y : I → F) (w : K → F) :
    (K → κ) × (I → β) × (K → γ) :=
  (fun k => cell k (w k), fun i => f (fun k => cell k (w k)) i (y i), fun k => g (fun k => cell k (w k)) k (w k))
/-- The values of coefficient i of y that fit the view x. -/
def pieceYG (Y : I → Finset F) (f : (K → κ) → I → F → β) (x : (K → κ) × (I → β) × (K → γ)) (i : I) : Finset F :=
  {s ∈ Y i | f x.1 i s = x.2.1 i}
/-- The values of coefficient k of w that fit the view x. -/
def pieceWG (cell : K → F → κ) (g : (K → κ) → K → F → γ) (x : (K → κ) × (I → β) × (K → γ)) (k : K) : Finset F :=
  {s ∈ ({w | cell k w = x.1 k} : Finset F) | g x.1 k s = x.2.2 k}

variable (Y : I → Finset F) (cell : K → F → κ) (f : (K → κ) → I → F → β) (g : (K → κ) → K → F → γ)

omit [CommRing F] [DecidableEq F] [Fintype K] [DecidableEq K] [Fintype κ] [Fintype β] [Fintype γ] in
theorem view_eq_iff (y : I → F) (w : K → F) (x : (K → κ) × (I → β) × (K → γ)) :
    (y ∈ Fintype.piFinset Y ∧ viewG cell f g y w = x) ↔
      y ∈ Fintype.piFinset (pieceYG Y f x) ∧ ∀ k, w k ∈ pieceWG cell g x k := by
  obtain ⟨a, b, c⟩ := x
  simp only [Fintype.mem_piFinset, viewG, pieceYG, pieceWG, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, rfl, rfl, rfl⟩
    exact ⟨fun i => ⟨hy i, rfl⟩, fun k => ⟨rfl, rfl⟩⟩
  · rintro ⟨hy, hw⟩
    obtain rfl : (fun k => cell k (w k)) = a := funext fun k => (hw k).1
    exact ⟨fun i => (hy i).1, rfl, funext fun i => (hy i).2, funext fun k => (hw k).2⟩

omit [CommRing F] in
theorem sum_viewG (D : (K → κ) × (I → β) × (K → γ) → ℝ) (w : (I → F) → K → F) :
    ∑ y ∈ Fintype.piFinset Y, D (viewG cell f g y (w y)) =
      ∑ x, D x * #{y ∈ Fintype.piFinset (pieceYG Y f x) | ∀ k, w y k ∈ pieceWG cell g x k} := by
  rw [← sum_fiberwise' _ (fun y => viewG cell f g y (w y)) D]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext y
  simp only [mem_filter]
  exact view_eq_iff Y cell f g y (w y) x

/-- The share of a view when w is uniform, times the number of nonces. -/
def shareG (x : (K → κ) × (I → β) × (K → γ)) : ℝ :=
  (∏ k, (#(pieceWG cell g x k) / Fintype.card F : ℝ)) * ∏ i, (#(pieceYG Y f x i) : ℝ)

omit [CommRing F] in
theorem sum_flatG (D : (K → κ) × (I → β) × (K → γ) → ℝ) :
    ∑ y ∈ Fintype.piFinset Y, 𝔼 w, D (viewG cell f g y w) = ∑ x, D x * shareG Y cell f g x := by
  rw [← expect_sum_comm, expect_eq_sum_div_card]
  simp only [fun w => sum_viewG Y cell f g D fun _ => w]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  have one : ∀ w : K → F, (#{y ∈ Fintype.piFinset (pieceYG Y f x) | ∀ k, w k ∈ pieceWG cell g x k} : ℝ) =
      if w ∈ Fintype.piFinset (pieceWG cell g x) then ∏ i, (#(pieceYG Y f x i) : ℝ) else 0 := by
    intro w
    rw [filter_const]
    simp only [Fintype.mem_piFinset]
    split_ifs <;> simp
  rw [← mul_sum, mul_div_assoc, shareG]
  simp only [one, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Fintype.card_piFinset, card_univ,
    Fintype.card_fun, Nat.cast_prod, Nat.cast_pow, prod_div_distrib, prod_const]
  rw [div_mul_eq_mul_div]

omit [CommRing F] [DecidableEq F] in
/-- The shares of the cells add up to one at each place. -/
theorem sum_cellsG [Nonempty F] (p : K → ℝ) :
    ∑ a : K → κ, ∏ k, (#({w | cell k w = a k} : Finset F) * p k / Fintype.card F : ℝ) = ∏ k, p k := by
  have h := prod_univ_sum (fun _ : K => (univ : Finset κ))
    fun k j => (#({w | cell k w = j} : Finset F) * p k / Fintype.card F : ℝ)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  refine prod_congr rfl fun k _ => ?_
  have hc : (Fintype.card F : ℝ) ≠ 0 := by simp
  rw [← sum_div, ← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ,
    mul_div_cancel_left₀ _ hc]

variable {ψ : AddChar F ℂ} {L : (I → F) → K → F} {L' : (K → F) → I → F} {psiY psiW : F → ℝ}
variable {Y cell f g}

theorem views_leG (hψ : ψ.IsPrimitive) (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i) (h0 : L' 0 = 0)
    (hY : ∀ a i x, ∑ b, ‖sumAt ψ {s ∈ Y i | f a i s = b} x‖ ≤ #(Y i) * psiY x)
    (hW : ∀ a k x, ∑ c, ‖sumAt ψ {s ∈ ({w | cell k w = a k} : Finset F) | g a k s = c} x‖ ≤
      #({w | cell k w = a k} : Finset F) * psiW x) :
    ∑ x, |(#{y ∈ Fintype.piFinset (pieceYG Y f x) | ∀ k, L y k ∈ pieceWG cell g x k} : ℝ) - shareG Y cell f g x| ≤
      #(Fintype.piFinset Y) * ∑ v ∈ univ.erase 0, (∏ k, psiW (v k)) * ∏ i, psiY (L' v i) := by
  refine (sum_le_sum fun x _ => count_le hψ adjoint h0 _ _).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v _ => ?_
  refine (sum_views
    (fun a k c => ‖sumAt ψ {s ∈ ({w | cell k w = a k} : Finset F) | g a k s = c} (v k)‖ / Fintype.card F)
    fun a i b => ‖sumAt ψ {s ∈ Y i | f a i s = b} (L' v i)‖).trans_le ?_
  calc _ ≤ ∑ a : K → κ, (∏ k, (#({w | cell k w = a k} : Finset F) * psiW (v k) / Fintype.card F : ℝ)) *
        ∏ i, (#(Y i) * psiY (L' v i) : ℝ) := by
        refine sum_le_sum fun a _ => ?_
        have n1 : ∀ k, 0 ≤ ∑ c, ‖sumAt ψ {s ∈ ({w | cell k w = a k} : Finset F) | g a k s = c} (v k)‖ /
            Fintype.card F := fun k => sum_nonneg fun _ _ => by positivity
        have n2 : ∀ i, 0 ≤ ∑ b, ‖sumAt ψ {s ∈ Y i | f a i s = b} (L' v i)‖ := fun i =>
          sum_nonneg fun _ _ => by positivity
        have l1 := prod_le_prod₀ (s := univ) (fun k _ => n1 k) fun k _ =>
          (sum_div _ _ _).ge.trans (div_le_div_of_nonneg_right (hW a k (v k)) (Nat.cast_nonneg _))
        exact mul_le_mul l1 (prod_le_prod₀ (fun i _ => n2 i) fun i _ => hY a i _) (prod_nonneg fun i _ => n2 i)
          ((prod_nonneg fun k _ => n1 k).trans l1)
    _ = _ := by
        rw [← sum_mul, sum_cellsG, prod_mul_distrib, Fintype.card_piFinset, Nat.cast_prod]
        ring

theorem test_leG (hψ : ψ.IsPrimitive) (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i) (h0 : L' 0 = 0)
    (hne : ∀ i, (Y i).Nonempty) (hY : ∀ a i x, ∑ b, ‖sumAt ψ {s ∈ Y i | f a i s = b} x‖ ≤ #(Y i) * psiY x)
    (hW : ∀ a k x, ∑ c, ‖sumAt ψ {s ∈ ({w | cell k w = a k} : Finset F) | g a k s = c} x‖ ≤
      #({w | cell k w = a k} : Finset F) * psiW x)
    (D : (K → κ) × (I → β) × (K → γ) → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) :
    |(𝔼 y ∈ Fintype.piFinset Y, D (viewG cell f g y (L y))) -
      𝔼 y ∈ Fintype.piFinset Y, 𝔼 w, D (viewG cell f g y w)| ≤
      (∑ v ∈ univ.erase 0, (∏ k, psiW (v k)) * ∏ i, psiY (L' v i)) / 2 := by
  have hN : (0 : ℝ) < #(Fintype.piFinset Y) := by
    exact_mod_cast (Fintype.piFinset_nonempty.2 hne).card_pos
  have total := views_leG hψ adjoint h0 hY hW
  have real := sum_viewG Y cell f g (fun _ => 1) L
  have flat := sum_flatG Y cell f g fun _ => 1
  simp only [Fintype.expect_const, one_mul] at real flat
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card (Fintype.piFinset Y), sum_viewG, sum_flatG, ← sub_div,
    abs_div, abs_of_pos hN, div_le_iff₀ hN]
  exact (half_le D _ _ hD (real.symm.trans flat)).trans (by linarith)

end Gen

/-- The view of `y` and `w`: the cell of each coefficient of `w` under its own map, and a mark on each coefficient of
`y` and of `w`. The marks may depend on all the cells. -/
def viewV {κ β γ : Type} (cell : Fin (6 * 256) → Fq → κ) (f : Vec 6 κ → Vec 5 (Fq → β))
    (g : Vec 6 κ → Vec 6 (Fq → γ)) (y : Vec 5 Fq) (w : Vec 6 Fq) : Vec 6 κ × Vec 5 β × Vec 6 γ :=
  let a : Vec 6 κ := fun k => cell k (w k)
  (a, fun i => f a i (y i), fun k => g a k (w k))

open Classical in
/-- **Pieces with one window for each coefficient.** For `y` uniform on a product of sets, no test `D` tells the view of
`y` and `A y` from the view of `y` and a uniform `w` with an advantage above half the bound. -/
theorem piecesV {κ β γ : Type} [Fintype κ] [Fintype β] [Fintype γ] (A : Mat) (Y : Vec 5 (Finset Fq))
    (cell : Fin (6 * 256) → Fq → κ) (f : Vec 6 κ → Vec 5 (Fq → β)) (g : Vec 6 κ → Vec 6 (Fq → γ))
    (psiY psiW : Fq → ℝ) (D : Vec 6 κ × Vec 5 β × Vec 6 γ → ℝ) (hne : ∀ i, (Y i).Nonempty)
    (hY : ∀ a i, Envelope psiY (Y i) (f a i)) (hW : ∀ a k, Envelope psiW {w | cell k w = a k} (g a k))
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) :
    |(𝔼 y ∈ Fintype.piFinset Y, D (viewV cell f g y (A.app y))) -
      𝔼 y ∈ Fintype.piFinset Y, 𝔼 w, D (viewV cell f g y w)| ≤ bound psiY psiW A / 2 := by
  classical
  simp only [Envelope, hat_eq] at hY hW
  have h := Gen.test_leG (ZMod.isPrimitive_stdAddChar q) (adj_dot A) (adj_zero A) hne hY hW D hD
  unfold bound
  exact h

end Nunatak.Band.Dealer
