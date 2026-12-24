import SeedEngine.Statement.Slots
import SeedEngine.Proof.SharingTools

/-! # Packed places, coordinates, anchors and the test across slots -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Polynomial Points

namespace Packing
variable {H R σ : Type} [CommRing R] [Fintype σ] {π : Points H R} (S : Slots π σ) {M B : Finset H}

/-- `I_s` is 1 at its slot and 0 at the others. -/
theorem basis_slot (s t : σ) : S.basis s (S.a t) = if s = t then 1 else 0 :=
  Interp.weight_node S.a univ (fun i _ j _ => S.apart i j) (mem_univ s) (mem_univ t)

/-- `I_s` has degree under `κ`. -/
theorem shares_basis (s : σ) (a : R) (T : Set H) :
    π.Shares a T (Fintype.card σ - 1) (fun j => S.basis s (π.x j)) (S.basis s a) :=
  ⟨Interp.zeros S.a (S.a s) (univ.erase s), (Interp.natDegree_zeros _ _ _).trans (card_erase_of_mem (mem_univ s)).le,
    Interp.eval_zeros _ _ _ _, fun _ _ => Interp.eval_zeros _ _ _ _⟩

omit [Fintype σ] in
/-- A product of `z - c i` has the degree of its number of factors. -/
theorem shares_prod {ι : Type} (c : ι → R) (t : Finset ι) (a : R) (T : Set H) :
    π.Shares a T #t (fun j => ∏ i ∈ t, (π.x j - c i)) (∏ i ∈ t, (a - c i)) :=
  ⟨∏ i ∈ t, (X - C (c i)), (natDegree_prod_le _ _).trans (card_eq_sum_ones t ▸ sum_le_sum fun _ _ => natDegree_X_sub_C_le _),
    by simp [eval_prod], fun _ _ => by simp [eval_prod]⟩

/-- A word is zero at the preparers outside its set. -/
theorem word_zero {j : H} (hj : j ∈ M) (hB : j ∉ B) : S.word M B j = 0 := by
  rw [Slots.word, prod_eq_zero (mem_sdiff.2 ⟨hj, hB⟩) (sub_self _), mul_zero]

/-- A word shares zero in each slot. -/
theorem shares_word (M B : Finset H) (s : σ) (T : Set H) :
    π.Shares (S.a s) T (Fintype.card σ + #(M \ B)) (S.word M B) 0 :=
  ((shares_prod S.a univ _ T).mul (shares_prod π.x (M \ B) _ T)).congr (fun _ _ => rfl)
    (by rw [prod_eq_zero (mem_univ s) (sub_self _), zero_mul])

/-- The cover of a preparer is the sum over all sets of the family. -/
theorem cover_eq (family : Finset (Finset H)) (w : Finset H → R) {j : H} (hj : j ∈ M) :
    S.cover M family w j = ∑ B ∈ family, w B * S.word M B j :=
  sum_filter_of_ne fun B _ h => by_contra fun hB => h (by rw [word_zero S hj hB, mul_zero])

/-- Covers from sets of `κ + 1` preparers share zero in each slot, with degree under `M`. -/
theorem shares_cover {family : Finset (Finset H)} (h : ∀ B ∈ family, B ⊆ M ∧ #B = Fintype.card σ + 1) (w : Finset H → R) (s : σ) :
    π.Shares (S.a s) M (#M - 1) (S.cover M family w) 0 :=
  (Shares.sum family (v := fun B => w B * 0) fun B hB => ((shares_word S M B s M).mono (by
    have := card_le_card (h B hB).1
    rw [card_sdiff_of_subset (h B hB).1, (h B hB).2] at *
    omega)).const_mul _).congr (fun _ hj => (cover_eq S family w hj).symm) (by simp)

/-- Sharings of degree `d` in single slots join into one polynomial of degree under `κ + d`. -/
theorem shares_joined {T : Set H} {d : ℕ} {y : σ → H → R} {τ : σ → R} (h : ∀ s, π.Shares (S.a s) T d (y s) (τ s)) (t : σ) :
    π.Shares (S.a t) T (Fintype.card σ - 1 + d) (fun j => ∑ s, S.basis s (π.x j) * y s j) (τ t) := by
  choose g hg hτ hy using h
  refine (Shares.sum univ (v := fun s => S.basis s (S.a t) * (g s).eval (S.a t)) fun s _ =>
    (shares_basis S s _ T).mul ⟨g s, hg s, rfl, hy s⟩).congr (fun _ _ => rfl) ?_
  simp [basis_slot, hτ]

omit [Fintype σ] in
/-- Decoding reads each slot of a polynomial of degree under `M`. -/
theorem decode_eq {d : ℕ} {m : H → R} {s : σ} {v : R} (h : π.Shares (S.a s) M d m v) (hd : d < #M) : S.decode M m s = v :=
  h.interpolate subset_rfl hd
end Packing

theorem packed : Packed := fun H R σ _ _ π S f M family w y τ hM hB hy => funext fun t => by
  have : 0 < Fintype.card σ := Fintype.card_pos_iff.2 ⟨t⟩
  exact Packing.decode_eq S ((((Packing.shares_joined S hy t).mono (by omega)).add (Packing.shares_cover S hB w t)).congr
    (fun _ _ => rfl) (add_zero _)) (by omega)

theorem coordinates : Coordinates := fun V R B _ _ _ _ θ τ b => by
  simp_rw [mul_comm (θ _), ← Algebra.smul_def]
  exact congrFun (θ.repr_sum_self τ) b

theorem anchors : Anchors := fun H _ n κ m G A group hA hG => by
  have : n * (κ - 1) < #(A ∩ G) := by
    have := card_le_card (show G ⊆ A ∩ G ∪ Aᶜ from fun j hj => by by_cases j ∈ A <;> simp [*])
    have := card_union_le (A ∩ G) Aᶜ
    omega
  obtain ⟨i, -, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := group) (t := univ) (n := κ - 1)
    (fun _ _ => mem_univ _) (by simpa using this)
  obtain ⟨O, hO, hκ⟩ := exists_subset_card_eq (show κ ≤ #{j ∈ A ∩ G | group j = i} by omega)
  exact ⟨O, hκ, hO.trans (filter_subset _ _), i, fun j hj => (mem_filter.1 (hO hj)).2⟩

namespace Across
variable {H R : Type} [CommRing R] {π : Points H R} {a : R} {T : Finset H}

/-- A point over the distance from the slot is the value over this distance, up to a polynomial of lower degree. -/
theorem split (ha : π.Slot a) {S : Set H} {f : ℕ} {p : H → R} {δ : R} (h : π.Shares a S f p δ) :
    ∃ g : R[X], g.natDegree ≤ f - 1 ∧
      ∀ j ∈ S, p j * Ring.inverse (π.x j - a) = δ * Ring.inverse (π.x j - a) + g.eval (π.x j) := by
  obtain ⟨g, hg, rfl, hp⟩ := h
  refine ⟨g /ₘ (X - C a), ?_, fun j hj => ?_⟩
  · nontriviality R
    rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
    omega
  · have e := congrArg (Polynomial.eval (π.x j)) (modByMonic_add_div g (X - C a))
    rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_C, hp j hj] at e
    rw [← e]
    linear_combination (g /ₘ (X - C a)).eval (π.x j) * Ring.mul_inverse_cancel _ (ha.symm j)

/-- The factor of `j` in the top coefficient of the polynomial through the points of `T`. -/
def top (π : Points H R) (T : Finset H) (j : H) : R := ∏ l ∈ T.erase j, Ring.inverse (π.x j - π.x l)

theorem weight_eq (ha : π.Slot a) {j : H} (hj : j ∈ T) :
    π.weight a T j * (π.x j - a) * ∏ l ∈ T, Ring.inverse (a - π.x l) = -top π T j := by
  have := Interp.prod_self π.x a T fun u _ => ha u
  rw [prod_mul_distrib, ← mul_prod_erase T _ hj] at this
  rw [weight, prod_mul_distrib, top]
  linear_combination -(∏ l ∈ T.erase j, Ring.inverse (π.x j - π.x l)) * this

/-- The top coefficient is zero below the top degree. -/
theorem top_low (ha : π.Slot a) {g : R[X]} (hg : g.natDegree + 1 < #T) : ∑ j ∈ T, top π T j * g.eval (π.x j) = 0 := by
  have := (((Shares.points π a T).sub_const a).mul (Shares.of_poly π a T (g := g) le_rfl)).interpolate subset_rfl (by omega)
  rw [sub_self, zero_mul] at this
  rw [← neg_eq_zero, ← sum_neg_distrib, ← zero_mul (∏ l ∈ T, Ring.inverse (a - π.x l)), ← this, sum_mul]
  exact sum_congr rfl fun j hj => by linear_combination -g.eval (π.x j) * weight_eq ha hj

/-- The top coefficient of the values `1 / (x_j - a)`. -/
theorem top_inverse (ha : π.Slot a) (hT : T.Nonempty) :
    ∑ j ∈ T, top π T j * Ring.inverse (π.x j - a) = -∏ l ∈ T, Ring.inverse (a - π.x l) := by
  rw [← one_mul (∏ l ∈ T, _), ← π.sum_weight a hT, sum_mul, ← sum_neg_distrib]
  exact sum_congr rfl fun j hj => by
    linear_combination Ring.inverse (π.x j - a) * weight_eq ha hj -
      (π.weight a T j * ∏ l ∈ T, Ring.inverse (a - π.x l)) * Ring.mul_inverse_cancel _ (ha.symm j)
end Across

theorem slotTest : SlotTest := fun H R σ _ _ π S f T p δ hf hp => by
  choose g hg hv using fun s => Across.split (S.slot s) (hp s)
  have hs : (∑ s, g s).natDegree ≤ f - 1 := natDegree_sum_le_of_forall_le _ _ fun s _ => hg s
  refine ⟨fun hT ⟨q, hq, hqv⟩ => ?_, fun h0 => ⟨∑ s, g s, hs, fun j hj => ?_⟩⟩
  · rcases isEmpty_or_nonempty σ with _ | ⟨⟨s₀⟩⟩
    · simp
    have low := Across.top_low (T := T) (S.slot s₀) (g := q - ∑ s, g s)
      (by have := (natDegree_sub_le _ _).trans (max_le hq hs); omega)
    have : ∀ j ∈ T, (q - ∑ s, g s).eval (π.x j) = ∑ s, δ s * Ring.inverse (π.x j - S.a s) := fun j hj => by
      rw [eval_sub, hqv j hj, eval_finsetSum, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by rw [hv s j hj, add_sub_cancel_right]
    rw [sum_congr rfl fun j hj => by rw [this j hj, mul_sum], sum_comm] at low
    rw [← neg_eq_zero, ← sum_neg_distrib, ← low]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_neg, ← Across.top_inverse (S.slot s) (card_pos.1 (by omega)), mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  · rw [eval_finsetSum]
    exact sum_congr rfl fun s _ => by rw [hv s j hj, h0, Pi.zero_apply, zero_mul, zero_add]

end SeedEngine.Proof
