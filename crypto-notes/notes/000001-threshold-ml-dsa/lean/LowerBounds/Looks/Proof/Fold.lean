import LowerBounds.Looks.Proof.JohnsonBest
/-! # Functions of a coalition that read only whether it holds `i` and how many members it has outside `S` -/
noncomputable section
namespace LowerBounds.Looks
open Finset
open scoped InnerProductSpace

variable {N T : ℕ} {S : Sets N T} {i : Fin N}

/-- The vector with the entries `f a c`, where `a` tells whether `U` holds `i`, and `c` counts the members of `U` outside `S`. -/
def fold (S : Sets N T) (i : Fin N) (f : Bool → ℕ → ℝ) : Vec N T := WithLp.toLp 2 fun U => f (decide (i ∈ U.1)) #(U.1 \ S.1)

theorem sum_three (hi : i ∈ S.1) (Y : Finset (Fin N)) (g : Bool → Bool → ℝ) :
    ∑ x ∈ Y, g (decide (x = i)) (decide (x ∈ S.1)) =
      (if i ∈ Y then g true true else 0) + #((Y ∩ S.1).erase i) * g false true + #(Y \ S.1) * g false false := by
  rw [← sum_inter_add_sum_sdiff Y S.1]
  congr 1
  · have a : ∑ x ∈ (Y ∩ S.1).erase i, g (decide (x = i)) (decide (x ∈ S.1)) = #((Y ∩ S.1).erase i) * g false true := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => by simp [(mem_erase.1 hx).1, (mem_inter.1 (mem_erase.1 hx).2).2]
    split_ifs with h
    · rw [← add_sum_erase _ _ (mem_inter.2 ⟨h, hi⟩), a]; simp [hi]
    · rw [← a, erase_eq_of_notMem fun h' => h (mem_inter.1 h').1, zero_add]
  · rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by
      have : x ≠ i := fun e => (mem_sdiff.1 hx).2 (e ▸ hi)
      simp [this, (mem_sdiff.1 hx).2]

/-- The sum over the ways to bring in an outsider, after one member has left. -/
def enter {R : Type} [CommRing R] (N T : ℕ) (f : Bool → ℕ → R) (a : Bool) (c : ℕ) (x : Bool) (c₀ : ℕ) : R :=
  (if a then 0 else f true c₀) + (a.toNat + c : ℕ) * f x c₀ + (N - T - c : ℕ) * f x (c₀ + 1)

/-- The sum over the neighbours, by kinds. -/
def around {R : Type} [CommRing R] (N T : ℕ) (f : Bool → ℕ → R) (a : Bool) (c : ℕ) : R :=
  (if a then enter N T f a c false c else 0) + (T - 1 - (a.toNat + c) : ℕ) * enter N T f a c a c + c * enter N T f a c a (c - 1)

theorem cards (hi : i ∈ S.1) (U : Sets N (T - 1)) :
    #((U.1 ∩ S.1).erase i) + ((decide (i ∈ U.1)).toNat + #(U.1 \ S.1)) = T - 1 ∧
      #((U.1ᶜ ∩ S.1).erase i) = (decide (i ∈ U.1)).toNat + #(U.1 \ S.1) ∧ #(U.1ᶜ \ S.1) + #(U.1 \ S.1) = N - T ∧
      #(S.1 \ U.1) = #(U.1 \ S.1) + 1 := by
  have hT := one_le hi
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

theorem swaps_fold (hi : i ∈ S.1) (f : Bool → ℕ → ℝ) (U : Sets N (T - 1)) :
    swaps (fun X => f (decide (i ∈ X)) #(X \ S.1)) U.1 = around N T f (decide (i ∈ U.1)) #(U.1 \ S.1) := by
  obtain ⟨c1, c2, c3, -⟩ := cards hi U
  have inner : ∀ x ∈ U.1, ∑ y ∈ U.1ᶜ, f (decide (i ∈ insert y (U.1.erase x))) #(insert y (U.1.erase x) \ S.1) =
      enter N T f (decide (i ∈ U.1)) #(U.1 \ S.1) (decide (i ∈ U.1) && !decide (x = i))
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
  rw [swaps, sum_congr rfl inner, sum_three hi U.1 fun p q => enter N T f (decide (i ∈ U.1)) #(U.1 \ S.1) (decide (i ∈ U.1) && !p)
    (if q then #(U.1 \ S.1) else #(U.1 \ S.1) - 1), around, show T - 1 - ((decide (i ∈ U.1)).toNat + #(U.1 \ S.1)) =
      #((U.1 ∩ S.1).erase i) by omega]
  by_cases h : i ∈ U.1 <;> simp [h]

theorem fold_mem (hi : i ∈ S.1) {j : ℕ} {f : Bool → ℕ → ℝ}
    (h : ∀ a, ∀ c ∈ range (N - T + 1), around N T f a c = theta N T j * f a c) : fold S i f ∈ space N T j :=
  mem_space.2 fun U => by
    have := (cards hi U).2.2.1
    exact (sum_neighbours (fun X => f (decide (i ∈ X)) #(X \ S.1)) U).trans ((swaps_fold hi f U).trans (h _ _ (mem_range.2 (by omega))))

theorem card_kind (hi : i ∈ S.1) (a : Bool) (c : ℕ) :
    #{U : Sets N (T - 1) | (decide (i ∈ U.1), #(U.1 \ S.1)) = (a, c)} = (T - 1).choose (a.toNat + c) * (N - T).choose c := by
  have hT := one_le hi
  have key := card_two (A := S.1.erase i) (B := S.1ᶜ) (disjoint_compl_right.mono_left (erase_subset _ _)) (a.toNat + c) (N - T - c)
  rw [card_erase_of_mem hi, S.2, card_compl, S.2, Fintype.card_fin] at key
  by_cases hc : N - T < c
  · rw [Nat.choose_eq_zero_of_lt hc, mul_zero, card_eq_zero, filter_eq_empty_iff]
    intro U _ e
    have := (cards hi U).2.2.1
    rw [(Prod.mk.inj e).2] at this
    omega
  rw [← Nat.choose_symm (not_lt.1 hc), ← key]
  refine card_bij (fun U _ => U.1ᶜ.erase i) (fun U hU => ?_) (fun U hU U' hU' e => ?_) fun Z hZ => ?_
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.1 hU).2
    obtain ⟨-, c2, c3, -⟩ := cards hi U
    refine mem_filter.2 ⟨mem_univ _, fun x hx => ?_, ?_, ?_⟩
    · by_cases h : x ∈ S.1 <;> simp [h, (mem_erase.1 hx).1]
    · rw [← c2]; congr 1; ext; simp; tauto
    · rw [← c3, Nat.add_sub_cancel]; congr 1; ext x; simp only [mem_inter, mem_erase, mem_compl, mem_sdiff]; grind
  · have a1 := (Prod.mk.inj (mem_filter.1 hU).2).1
    have a2 := (Prod.mk.inj (mem_filter.1 hU').2).1
    refine Subtype.ext (Finset.ext fun x => ?_)
    have := (congrArg (x ∈ ·) e).to_iff
    have b : i ∈ U.1 ↔ i ∈ U'.1 := by simpa using a1.trans a2.symm
    simp only [mem_erase, mem_compl] at this
    grind
  · obtain ⟨z1, z2, z3⟩ := (mem_filter.1 hZ).2
    have ni : i ∉ Z := fun h => by simpa [hi] using z1 h
    have e1 : Z ∩ S.1.erase i = Z ∩ S.1 := by ext x; simp only [mem_inter, mem_erase]; grind
    have e2 : Z ∩ S.1ᶜ = Z \ S.1 := (sdiff_eq_inter_compl _ _).symm
    have cz := card_sdiff_add_card_inter Z S.1
    have hN := le_parties S
    have c3 := card_sdiff_add_card_inter S.1ᶜ Z
    rw [card_compl, S.2, Fintype.card_fin, inter_comm, z3] at c3
    rw [e1] at z2
    rw [e2] at z3
    cases a
    · refine ⟨⟨(insert i Z)ᶜ, ?_⟩, mem_filter.2 ⟨mem_univ _, Prod.ext (by simp) ?_⟩, by simp [ni]⟩
      · rw [card_compl, card_insert_of_notMem ni, Fintype.card_fin]
        simp only [Bool.toNat_false] at z2
        omega
      · rw [show (insert i Z)ᶜ \ S.1 = S.1ᶜ \ Z by ext x; simp only [mem_sdiff, mem_compl, mem_insert]; grind]
        simp only
        omega
    · refine ⟨⟨Zᶜ, ?_⟩, mem_filter.2 ⟨mem_univ _, Prod.ext (by simp [ni]) ?_⟩, by simp [ni]⟩
      · rw [card_compl, Fintype.card_fin]
        simp only [Bool.toNat_true] at z2
        omega
      · rw [show Zᶜ \ S.1 = S.1ᶜ \ Z by ext x; simp only [mem_sdiff, mem_compl]; grind]
        simp only
        omega

/-- A sum over all coalitions, by kinds. -/
theorem sum_kinds (hi : i ∈ S.1) (f : Bool → ℕ → ℝ) :
    ∑ U : Sets N (T - 1), f (decide (i ∈ U.1)) #(U.1 \ S.1) = ∑ c ∈ range (N - T + 1),
      ((T - 1).choose c * (N - T).choose c * f false c + (T - 1).choose (1 + c) * (N - T).choose c * f true c) := by
  rw [← sum_fiberwise_of_maps_to (t := univ ×ˢ range (N - T + 1)) (g := fun U : Sets N (T - 1) => (decide (i ∈ U.1), #(U.1 \ S.1)))
    fun U _ => mem_product.2 ⟨mem_univ _, mem_range.2 (by have := (cards hi U).2.2.1; simp only; omega)⟩, sum_product_right]
  refine sum_congr rfl fun c _ => ?_
  have a : ∀ a : Bool, ∑ U : Sets N (T - 1) with (decide (i ∈ U.1), #(U.1 \ S.1)) = (a, c), f (decide (i ∈ U.1)) #(U.1 \ S.1) =
      (T - 1).choose (a.toNat + c) * (N - T).choose c * f a c := fun a => by
    rw [← Nat.cast_mul, ← card_kind hi, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun U hU => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (mem_filter.1 hU).2
      rw [h1, h2]
  rw [Fintype.sum_bool, a, a, add_comm]
  simp

end LowerBounds.Looks
