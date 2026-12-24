import LowerBounds.Epochs.Proof.Numbers
import LowerBounds.Looks.Proof.FoldCheck
/-! # Functions of a set of `r` that read only whether it holds `i` and how many members it has outside `S` -/
noncomputable section
namespace LowerBounds.Epochs
open Finset LowerBounds.Looks
open scoped InnerProductSpace

variable {N T r : ℕ} {S : Sets N T} {i : Fin N}

/-- The vector with the entries `f a c`, where `a` tells whether `U` holds `i`, and `c` counts the members of `U` outside `S`. -/
def fold (r : ℕ) (S : Sets N T) (i : Fin N) (f : Bool → ℕ → ℝ) : Vec N (r + 1) :=
  WithLp.toLp 2 fun U => f (decide (i ∈ U.1)) #(U.1 \ S.1)

/-- The sum over the ways to bring in an outsider, after one member has left. -/
def enter {R : Type} [CommRing R] (N T r : ℕ) (f : Bool → ℕ → R) (a : Bool) (c : ℕ) (x : Bool) (c₀ : ℕ) : R :=
  (if a then 0 else f true c₀) + (T - 1 - r + (a.toNat + c) : ℕ) * f x c₀ + (N - T - c : ℕ) * f x (c₀ + 1)

/-- The sum over the neighbours, by kinds. -/
def around {R : Type} [CommRing R] (N T r : ℕ) (f : Bool → ℕ → R) (a : Bool) (c : ℕ) : R :=
  (if a then enter N T r f a c false c else 0) + (r - (a.toNat + c) : ℕ) * enter N T r f a c a c + c * enter N T r f a c a (c - 1)

theorem cards (hr : r < T) (hi : i ∈ S.1) (U : Sets N r) :
    #((U.1 ∩ S.1).erase i) + ((decide (i ∈ U.1)).toNat + #(U.1 \ S.1)) = r ∧
      #((U.1ᶜ ∩ S.1).erase i) = T - 1 - r + ((decide (i ∈ U.1)).toNat + #(U.1 \ S.1)) ∧ #(U.1ᶜ \ S.1) + #(U.1 \ S.1) = N - T ∧
      #(S.1 \ U.1) = T - r + #(U.1 \ S.1) := by
  have a := card_sdiff_add_card_inter U.1 S.1
  have b := card_sdiff_add_card_inter S.1 U.1
  have c := card_sdiff_add_card_inter S.1ᶜ U.1
  have e1 : U.1ᶜ ∩ S.1 = S.1 \ U.1 := by ext; simp [and_comm]
  have e2 : U.1ᶜ \ S.1 = S.1ᶜ \ U.1 := by ext; simp [and_comm]
  have e3 : S.1ᶜ ∩ U.1 = U.1 \ S.1 := by ext; simp [and_comm]
  rw [U.2] at a
  rw [S.2, inter_comm] at b
  rw [card_compl, S.2, Fintype.card_fin, e3, ← e2] at c
  rw [e1]
  by_cases h : i ∈ U.1
  · have := card_erase_add_one (mem_inter.2 ⟨h, hi⟩)
    rw [erase_eq_of_notMem (s := S.1 \ U.1) (by simp [h])]
    simp only [h, decide_true, Bool.toNat_true]
    omega
  · have := card_erase_add_one (mem_sdiff.2 ⟨hi, h⟩)
    rw [erase_eq_of_notMem (s := U.1 ∩ S.1) (by simp [h])]
    simp only [h, decide_false, Bool.toNat_false]
    omega

theorem swaps_fold (hr : r < T) (hi : i ∈ S.1) (f : Bool → ℕ → ℝ) (U : Sets N r) :
    swaps (fun X => f (decide (i ∈ X)) #(X \ S.1)) U.1 = around N T r f (decide (i ∈ U.1)) #(U.1 \ S.1) := by
  obtain ⟨c1, c2, c3, -⟩ := cards hr hi U
  have inner : ∀ x ∈ U.1, ∑ y ∈ U.1ᶜ, f (decide (i ∈ insert y (U.1.erase x))) #(insert y (U.1.erase x) \ S.1) =
      enter N T r f (decide (i ∈ U.1)) #(U.1 \ S.1) (decide (i ∈ U.1) && !decide (x = i))
        (if decide (x ∈ S.1) then #(U.1 \ S.1) else #(U.1 \ S.1) - 1) := fun x hx => by
    have e : #(U.1.erase x \ S.1) = if decide (x ∈ S.1) then #(U.1 \ S.1) else #(U.1 \ S.1) - 1 := by
      rw [erase_sdiff_comm]
      by_cases h : x ∈ S.1
      · simp [h]
      · simp [h, card_erase_of_mem (mem_sdiff.2 ⟨hx, h⟩)]
    rw [← e, enter, ← c2, show N - T - #(U.1 \ S.1) = #(U.1ᶜ \ S.1) by omega]
    refine Eq.trans (sum_congr rfl fun y hy => ?_) ((sum_three hi U.1ᶜ fun p q =>
      f (p || (decide (i ∈ U.1) && !decide (x = i))) (if q then #(U.1.erase x \ S.1) else #(U.1.erase x \ S.1) + 1)).trans ?_)
    · have hy := mem_compl.1 hy
      congr 1
      · rw [Bool.eq_iff_iff]
        simp only [mem_insert, mem_erase, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        grind
      · by_cases h : y ∈ S.1
        · simp [h, insert_sdiff_of_mem]
        · rw [insert_sdiff_of_notMem _ h, card_insert_of_notMem fun h' => hy (mem_of_mem_erase (mem_sdiff.1 h').1)]
          simp [h]
    · by_cases h : i ∈ U.1 <;> simp [h]
  rw [swaps, sum_congr rfl inner, sum_three hi U.1 fun p q => enter N T r f (decide (i ∈ U.1)) #(U.1 \ S.1) (decide (i ∈ U.1) && !p)
    (if q then #(U.1 \ S.1) else #(U.1 \ S.1) - 1), around, show r - ((decide (i ∈ U.1)).toNat + #(U.1 \ S.1)) =
      #((U.1 ∩ S.1).erase i) by omega]
  by_cases h : i ∈ U.1 <;> simp [h]

theorem fold_mem (hr : r < T) (hi : i ∈ S.1) {k : ℕ} {f : Bool → ℕ → ℝ}
    (h : ∀ a, ∀ c ∈ range (N - T + 1), a.toNat + c ≤ r → around N T r f a c = theta N (r + 1) k * f a c) :
    fold r S i f ∈ Looks.space N (r + 1) k :=
  mem_space.2 fun U => by
    obtain ⟨c1, -, c3, -⟩ := cards hr hi U
    exact (sum_neighbours (fun X => f (decide (i ∈ X)) #(X \ S.1)) U).trans
      ((swaps_fold hr hi f U).trans (h _ _ (mem_range.2 (by omega)) (by omega)))

theorem card_kind (hr : r < T) (hi : i ∈ S.1) (a : Bool) (c : ℕ) (h : a.toNat + c ≤ r) :
    #{U : Sets N r | (decide (i ∈ U.1), #(U.1 \ S.1)) = (a, c)} = (T - 1).choose (r - (a.toNat + c)) * (N - T).choose c := by
  have key := card_two (A := S.1.erase i) (B := S.1ᶜ) (disjoint_compl_right.mono_left (erase_subset _ _)) (r - (a.toNat + c)) c
  rw [card_erase_of_mem hi, S.2, card_compl, S.2, Fintype.card_fin] at key
  rw [← key]
  have e1 : ∀ Z : Finset (Fin N), Z.erase i ∩ S.1.erase i = (Z ∩ S.1).erase i := fun Z => by ext x; simp only [mem_inter, mem_erase]; grind
  have e2 : ∀ Z : Finset (Fin N), Z.erase i ∩ S.1ᶜ = Z \ S.1 := fun Z => by
    ext x; simp only [mem_inter, mem_erase, mem_compl, mem_sdiff]; grind
  refine card_bij (fun U _ => U.1.erase i) (fun U hU => ?_) (fun U hU U' hU' e => ?_) fun Z hZ => ?_
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.1 hU).2
    have := (cards hr hi U).1
    refine mem_filter.2 ⟨mem_univ _, fun x hx => ?_, by rw [e1]; omega, by rw [e2]⟩
    by_cases h : x ∈ S.1 <;> simp [h, (mem_erase.1 hx).1]
  · have a1 := (Prod.mk.inj (mem_filter.1 hU).2).1
    have a2 := (Prod.mk.inj (mem_filter.1 hU').2).1
    refine Subtype.ext (Finset.ext fun x => ?_)
    have := (congrArg (x ∈ ·) e).to_iff
    have b : i ∈ U.1 ↔ i ∈ U'.1 := by simpa using a1.trans a2.symm
    simp only [mem_erase] at this
    grind
  · obtain ⟨z1, z2, z3⟩ := (mem_filter.1 hZ).2
    have ni : i ∉ Z := fun h => by simpa [hi] using z1 h
    rw [← erase_eq_of_notMem ni, e1, erase_eq_of_notMem fun h => ni (mem_inter.1 h).1] at z2
    rw [← erase_eq_of_notMem ni, e2] at z3
    have cz := card_sdiff_add_card_inter Z S.1
    cases a
    · exact ⟨⟨Z, by simp only [Bool.toNat_false] at z2 h; omega⟩, mem_filter.2 ⟨mem_univ _, Prod.ext (by simp [ni]) z3⟩, by simp [ni]⟩
    · refine ⟨⟨insert i Z, ?_⟩, mem_filter.2 ⟨mem_univ _, Prod.ext (by simp) ?_⟩, by simp [ni]⟩
      · rw [card_insert_of_notMem ni]
        simp only [Bool.toNat_true] at z2 h
        omega
      · simpa [insert_sdiff_of_mem _ hi] using z3

/-- The number of sets of a kind. -/
def count (N T r : ℕ) (a : Bool) (c : ℕ) : ℕ := if a.toNat + c ≤ r then ch (T - 1) (r - (a.toNat + c)) * ch (N - T) c else 0

/-- A sum over all sets, by kinds. -/
theorem sum_kinds (hr : r < T) (hi : i ∈ S.1) (f : Bool → ℕ → ℝ) :
    ∑ U : Sets N r, f (decide (i ∈ U.1)) #(U.1 \ S.1) =
      ∑ c ∈ range (N - T + 1), (count N T r false c * f false c + count N T r true c * f true c) := by
  rw [← sum_fiberwise_of_maps_to (t := univ ×ˢ range (N - T + 1)) (g := fun U : Sets N r => (decide (i ∈ U.1), #(U.1 \ S.1)))
    fun U _ => mem_product.2 ⟨mem_univ _, mem_range.2 (by have := (cards hr hi U).2.2.1; simp only; omega)⟩, sum_product_right]
  refine sum_congr rfl fun c _ => ?_
  have a : ∀ a : Bool, ∑ U : Sets N r with (decide (i ∈ U.1), #(U.1 \ S.1)) = (a, c), f (decide (i ∈ U.1)) #(U.1 \ S.1) =
      count N T r a c * f a c := fun a => by
    rw [sum_congr rfl (g := fun _ => f a c) fun U hU => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (mem_filter.1 hU).2
      rw [h1, h2], sum_const, nsmul_eq_mul, count]
    split_ifs with h
    · rw [card_kind hr hi a c h, ch_eq, ch_eq]
    · rw [filter_eq_empty_iff.2 fun U _ e => h (by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have := (cards hr hi U).1
        omega), card_empty]
  rw [Fintype.sum_bool, a, a, add_comm]

/-- A split of the even vector into folded eigenvectors gives the numbers `o_k`. -/
theorem o_of_folds (hr : r < T) (hN : T ≤ N) {w : ℕ → Bool → ℕ → ℝ}
    (h1 : ∀ k ∈ Icc 0 (min r (N - r)), ∀ a, ∀ c ∈ range (N - T + 1), a.toNat + c ≤ r →
      around N T r (w k) a c = ((r - k) * (N - r - k) - k) * w k a c)
    (h2 : ∀ a, ∀ c ∈ range (N - T + 1), a.toNat + c ≤ r →
      ∑ k ∈ Icc 0 (min r (N - r)), w k a c = if a then 0 else 1 / ((T - r + c : ℕ) : ℝ)) {k : ℕ} (hk : k ∈ Icc 0 (min r (N - r))) :
    o N T r k = √(dim N k / N.choose r *
      ∑ c ∈ range (N - T + 1), (count N T r false c * w k false c ^ 2 + count N T r true c * w k true c ^ 2)) := by
  obtain ⟨⟨S, i⟩, hp⟩ := pairs_nonempty hr hN
  have hi : i ∈ S.1 := mem_pairs.1 hp
  have h : r < N := hr.trans_le hN
  have e : (even r (S, i) : Vec N (r + 1)) = ∑ k ∈ orders N (r + 1), fold r S i (w k) := by
    ext U
    obtain ⟨c1, -, c3, c4⟩ := cards hr hi U
    have := h2 (decide (i ∈ U.1)) #(U.1 \ S.1) (mem_range.2 (by omega)) (by omega)
    rw [orders_eq h]
    by_cases h : i ∈ U.1 <;> simpa [even, fold, h, c4] using this.symm
  rw [← oAt_eq_o hp, oAt_eq, e, proj_of_sum (by omega) h (fun k hk => fold_mem hr hi fun a c hc ha => by
    rw [h1 k (orders_eq h ▸ hk) a c hc ha, theta]; push_cast; ring) (orders_eq h ▸ hk), ← sum_kinds hr hi fun a c => w k a c ^ 2,
    Real.sqrt_mul' _ (sum_nonneg fun _ _ => sq_nonneg _), EuclideanSpace.norm_eq]
  simp [fold]

end LowerBounds.Epochs
