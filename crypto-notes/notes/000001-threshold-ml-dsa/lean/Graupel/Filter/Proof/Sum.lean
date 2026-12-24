import Graupel.Filter.Proof.Corr
import Graupel.Filter.Proof.Partners
import Graupel.Filter.Proof.Series
/-! # The chance that the squares of the coefficients of c c* add up to more than 1,250 -/
namespace Graupel.Filter
open Finset Common.Challenge
set_option linter.constructorNameAsVariable false
attribute [local irreducible] ball

/-! ## Products of coefficients -/
def mono (l : List (Fin 256)) (c : Fin 256 → ℤ) : ℤ := (l.map c).prod
def flip (p : Fin 256) (c : Fin 256 → ℤ) : Fin 256 → ℤ := Function.update c p (-c p)
theorem mono_flip (l p c) : mono l (flip p c) = (-1) ^ l.count p * mono l c := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [mono, List.map_cons, List.prod_cons, ← mono, ih, mono, mono, List.map_cons, List.prod_cons, List.count_cons]
    by_cases e : a = p
    · subst e; simp [flip, pow_succ]; ring
    · simp [flip, e]; ring
theorem flip_flip (p c) : flip p (flip p c) = c := by simp [flip]
theorem flip_mem {p c} (hc : c ∈ ball 49) : flip p c ∈ ball 49 := by
  rw [mem_ball] at hc ⊢
  refine ⟨fun k => ?_, hc.2 ▸ congrArg card (filter_congr fun k _ => ?_)⟩ <;> by_cases e : k = p
  · subst e; rcases hc.1 k with h | h | h <;> simp [flip, h]
  · simpa [flip, e] using hc.1 k
  · subst e; simp [flip]
  · simp [flip, e]
theorem sum_mono_odd {l p} (h : Odd (l.count p)) : ∑ c ∈ ball 49, mono l c = 0 := by
  have : ∑ c ∈ ball 49, mono l c = ∑ c ∈ ball 49, -mono l c :=
    sum_nbij' (flip p) (flip p) (fun _ => flip_mem) (fun _ => flip_mem) (fun _ _ => flip_flip ..) (fun _ _ => flip_flip ..)
      fun c _ => by rw [mono_flip, h.neg_one_pow]; ring
  rw [sum_neg_distrib] at this; omega
/-- The number of challenges that are nonzero on t given places. -/
def cover (t : ℕ) : ℕ := Nat.descFactorial (256 - t) (49 - t) / Nat.factorial (49 - t) * 2 ^ 49
theorem sum_cover (T : Finset (Fin 256)) : ∑ c ∈ ball 49, ∏ k ∈ T, c k * c k ≤ cover #T := by
  have e := sum_ball_prod 49 fun k j => if k ∈ T then j * j else 1
  simp only [prod_ite_mem, univ_inter] at e
  rw [e, ← sum_filter_of_ne (p := (T ⊆ ·)) fun S _ h k hk => by_contra fun n => h (prod_eq_zero (mem_univ k) (by simp [hk, n]))]
  refine (sum_le_card_nsmul _ _ (2 ^ 49) fun S hS => ?_).trans ?_
  · obtain ⟨m, sub⟩ := mem_filter.1 hS
    rw [prod_congr rfl fun k _ => show _ = if k ∈ S then (2 : ℤ) else 1 by
      by_cases a : k ∈ S <;> by_cases b : k ∈ T <;> simp [a, b]; exact a (sub b), prod_ite_mem, univ_inter, prod_const,
      (mem_powersetCard.1 m).2]
  · rw [cover, ← Nat.choose_eq_descFactorial_div_factorial, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
    rw [show 256 - #T = #(Tᶜ) by simp [card_compl], ← card_powersetCard]
    refine card_le_card_of_injOn (· \ T) (fun S hS => ?_) fun S hS S' hS' e => ?_
    · obtain ⟨m, sub⟩ := mem_filter.1 hS
      exact mem_powersetCard.2 ⟨fun k hk => mem_compl.2 (mem_sdiff.1 hk).2, by rw [card_sdiff_of_subset sub, (mem_powersetCard.1 m).2]⟩
    · rw [← sdiff_union_of_subset (mem_filter.1 hS).2, ← sdiff_union_of_subset (mem_filter.1 hS').2]; exact congrArg (· ∪ T) e
theorem mono_le {c} (hc : c ∈ ball 49) (l l' : List (Fin 256)) : |mono (l ++ l') c| ≤ ∏ k ∈ l.toFinset, c k * c k := by
  by_cases z : ∃ k ∈ l, c k = 0
  · obtain ⟨k, hk, z⟩ := z
    rw [mono, List.prod_eq_zero (List.mem_map.2 ⟨k, List.mem_append_left _ hk, z⟩)]
    exact prod_nonneg fun _ _ => mul_self_nonneg _
  rw [prod_eq_one fun k hk => by
    rcases (mem_ball.1 hc).1 k with h | h | h
    exacts [by simp [h], (z ⟨k, List.mem_toFinset.1 hk, h⟩).elim, by simp [h]]]
  generalize l ++ l' = m
  induction m with
  | nil => simp [mono]
  | cons a m ih =>
    rw [mono, List.map_cons, List.prod_cons, abs_mul, ← mono]
    rcases (mem_ball.1 hc).1 a with h | h | h <;> simp [h, ih]

/-! ## The sum, split into its diagonal and the rest -/
def turn (k i : Fin 256) : ℤ := (-1) ^ ((i.val + k.val) / 256)
theorem term_eq (c : Fin 256 → ℤ) (k i : Fin 256) : c i * ext c (i + k) = turn k i * (c i * c (i + k)) := by
  rw [ext, turn, show Fin.ofNat 256 (i + k) = i + k from Fin.ext (by simp [Fin.val_add])]; ring
theorem turn_sq (k i) : turn k i * turn k i = 1 := by rw [turn, ← mul_pow]; simp
theorem abs_turn (k i) : |turn k i| = 1 := by simp [turn]
def near : Finset (Fin 256) := {k | 1 ≤ k.val ∧ k.val ≤ 127}
def quads : Finset Quad := near ×ˢ (univ : Finset (Fin 256)).offDiag
theorem ok_of {q} (h : q ∈ quads) : q.Ok := by
  simp only [quads, near, mem_product, mem_filter, mem_offDiag, mem_univ, true_and] at h; exact ⟨h.1.1, h.1.2, h.2⟩
def sign (q : Quad) : ℤ := turn q.1 q.2.1 * turn q.1 q.2.2
def rest (c : Fin 256 → ℤ) : ℤ := ∑ q ∈ quads, sign q * mono q.places c
def pairs (c : Fin 256 → ℤ) (k : Fin 256) : ℤ := ∑ i, c i * c i * (c (i + k) * c (i + k))
theorem split_sum (c) : ∑ k ∈ near, corr c k ^ 2 = ∑ k ∈ near, pairs c k + rest c := by
  rw [rest, quads, sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [corr, sq, sum_mul_sum, ← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag, pairs]
  simp only [term_eq]
  congr 1
  · exact sum_congr rfl fun i _ => by linear_combination (c i * c i * (c (i + k) * c (i + k))) * turn_sq k i
  · exact sum_congr rfl fun x _ => by simp only [sign, mono, Quad.places, List.map, List.prod_cons, List.prod_nil]; ring
theorem pairs_le {c} (hc : c ∈ ball 49) : ∑ k ∈ near, pairs c k ≤ 1176 := by
  have all : ∑ k, pairs c k = 49 * 49 := by
    simp only [pairs]
    rw [sum_comm, ← sum_sq hc, sum_mul]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, ← Equiv.sum_comp (Equiv.addLeft i) fun j => c j * c j]; rfl
  have zero : pairs c 0 = 49 := by
    rw [← sum_sq hc]
    exact sum_congr rfl fun i _ => by rcases (mem_ball.1 hc).1 i with h | h | h <;> simp [h]
  have back (k) : pairs c (-k) = pairs c k := by
    rw [pairs, ← Equiv.sum_comp (Equiv.addRight k)]; simp [pairs, mul_comm]
  have twin : ∑ k ∈ near.image (- ·), pairs c k = ∑ k ∈ near, pairs c k := by
    rw [sum_image fun _ _ _ _ h => neg_injective h]; simp only [back]
  have le := sum_le_sum_of_subset_of_nonneg (f := pairs c) (subset_univ (insert 0 (near ∪ near.image (- ·))))
    fun k _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [sum_insert (by decide +kernel), sum_union (by decide +kernel), twin, zero, all] at le
  omega
theorem near_card : #near = 127 := by decide +kernel
theorem quads_eq : quads = near ×ˢ (univ : Finset (Fin 256)).offDiag := by rw [quads]
attribute [local irreducible] near quads
theorem sum_rest : ∑ c ∈ ball 49, rest c = 0 := by
  simp only [rest]
  rw [sum_comm]
  exact sum_eq_zero fun q hq => by obtain ⟨p, h⟩ := exists_odd (ok_of hq); rw [← mul_sum, sum_mono_odd h, mul_zero]
open Classical in
theorem card_places {q : Quad} (h : q.Ok) : #q.places.toFinset = if q.Path then 3 else 4 := by
  have n := apart h
  have a := carry q.2.1 q.1; have b := carry q.2.2 q.1
  have two : ¬ (q.2.1 + q.1 = q.2.2 ∧ q.2.2 + q.1 = q.2.1) := by unfold Quad.Ok at h; omega
  obtain ⟨-, -, ne⟩ := h
  simp only [Quad.places, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  by_cases u : q.2.1 + q.1 = q.2.2
  · rw [if_pos (show q.Path from .inl u), u, insert_idem, card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
      card_pair n.2.1]
  by_cases v : q.2.2 + q.1 = q.2.1
  · rw [if_pos (show q.Path from .inr v), insert_eq_of_mem (by simp [v]),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto), card_pair n.2.1]
  · rw [if_neg (show ¬ q.Path from fun h => h.elim u v), card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto), card_pair n.2.1]
open Classical in
theorem sum_rest_sq : ∑ c ∈ ball 49, rest c ^ 2 ≤ 4 * (127 * 256 * 255 * cover 4 + 2 * 127 * 256 * cover 3) := by
  have one (q) (hq : q ∈ quads) : ∑ q' ∈ quads, ∑ c ∈ ball 49, sign q * mono q.places c * (sign q' * mono q'.places c) ≤
      4 * (cover 4 + if q.Path then (cover 3 : ℤ) else 0) := by
    let P (q' : Quad) : Prop := ∀ p, Odd (q.places.count p) ↔ Odd (q'.places.count p)
    have form (q') : ∑ c ∈ ball 49, sign q * mono q.places c * (sign q' * mono q'.places c) =
        sign q * sign q' * ∑ c ∈ ball 49, mono (q.places ++ q'.places) c := by
      rw [mul_sum]; exact sum_congr rfl fun c _ => by simp only [mono, List.map_append, List.prod_append]; ring
    rw [← sum_filter_of_ne (p := P) fun q' _ h p => by_contra fun n => h (by
      rw [form, sum_mono_odd (p := p) (by rw [List.count_append, Nat.odd_add, ← Nat.not_odd_iff_even]; tauto), mul_zero])]
    refine (sum_le_card_nsmul _ _ (cover #q.places.toFinset : ℤ) fun q' _ => ?_).trans ?_
    · rw [form]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, sign, sign, abs_mul, abs_mul, abs_turn, abs_turn, abs_turn, abs_turn]
      simpa using (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun c hc => mono_le hc _ _).trans (sum_cover _))
    · have few : #{q' ∈ quads | P q'} ≤ 4 := (card_le_card_of_injOn Quad.key (t := (partners q).toFinset) (fun q' h =>
        List.mem_toFinset.2 (mem_partners (ok_of hq) (ok_of (mem_filter.1 h).1) (mem_filter.1 h).2)) key_inj.injOn).trans
          ((List.toFinset_card_le _).trans (length_partners q).le)
      rw [nsmul_eq_mul, card_places (ok_of hq)]
      refine mul_le_mul (by exact_mod_cast few) ?_ (by positivity) (by norm_num)
      split_ifs <;> simp
  have paths : #{q ∈ quads | q.Path} ≤ 2 * 127 * 256 := by
    refine (card_le_card (t := (near ×ˢ univ).image (fun x => (x.1, x.2, x.2 + x.1)) ∪
      (near ×ˢ univ).image fun x => (x.1, x.2 + x.1, x.2)) fun ⟨k, i, j⟩ h => ?_).trans ((card_union_le ..).trans
        ((add_le_add card_image_le card_image_le).trans (by simp [near_card])))
    obtain ⟨m, e⟩ := mem_filter.1 h
    rw [quads_eq] at m
    obtain rfl | rfl : i + k = j ∨ j + k = i := e
    exacts [mem_union_left _ (mem_image.2 ⟨(k, i), mem_product.2 ⟨(mem_product.1 m).1, mem_univ _⟩, rfl⟩),
      mem_union_right _ (mem_image.2 ⟨(k, j), mem_product.2 ⟨(mem_product.1 m).1, mem_univ _⟩, rfl⟩)]
  simp only [rest, sq, sum_mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun q hq => (sum_comm.trans_le (one q hq))).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, show #quads = 127 * (256 * 256 - 256) by
    rw [quads_eq, card_product, offDiag_card, near_card]; simp]
  simp only [nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℤ).2 paths) (Nat.cast_nonneg (cover 3))
  push_cast at this ⊢; linarith
theorem sum_tail : 10 ^ 4 * #{c ∈ ball 49 | 1250 < ∑ k ∈ near, corr c k ^ 2} ≤ 8818 * #(ball 49) := by
  have low : (634 ^ 2 * #{c ∈ ball 49 | 1250 < ∑ k ∈ near, corr c k ^ 2} : ℤ) ≤ ∑ c ∈ ball 49, (rest c + 559) ^ 2 := by
    rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun c hc => ?_
    split_ifs with h
    · have := pairs_le hc
      rw [split_sum] at h
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 634) (by omega : 634 ≤ rest c + 559) 2
    · simpa using sq_nonneg _
  simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_rest, sum_const, nsmul_eq_mul] at low
  have v := sum_rest_sq
  have room : 4 * (127 * 256 * 255 * cover 4 + 2 * 127 * 256 * cover 3) ≤ 41940 * cover 0 := by decide +kernel
  rw [show cover 0 = #(ball 49) by rw [card_ball, Nat.choose_eq_descFactorial_div_factorial]; rfl] at room
  have := Nat.cast_le (α := ℤ).2 room
  push_cast at this
  omega
end Graupel.Filter
