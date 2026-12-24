import SeedEngine.Statement.Slots
/-! Interpolation over points with unit differences, and words: vectors of points that decode to zero on all slots. -/
noncomputable section
namespace SeedEngine.Proof.Cover
open Finset Function Classical Polynomial
variable {H R σ ι : Type} [CommRing R]

/-- A polynomial with more zeros than its degree, at points with unit differences, is zero. -/
theorem zero_of_roots (x : ι → R) (T : Finset ι) (apart : ∀ i ∈ T, ∀ k ∈ T, i ≠ k → IsUnit (x i - x k)) {g : R[X]}
    (hd : g.degree < #T) (hz : ∀ i ∈ T, g.eval (x i) = 0) : g = 0 := by
  nontriviality R
  induction T using Finset.induction_on generalizing g with
  | empty => simpa using hd
  | insert i T hi ih =>
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 (hz i (mem_insert_self ..))
    rw [ih (fun k hk l hl => apart k (mem_insert_of_mem hk) l (mem_insert_of_mem hl)) (g := q) ?_ fun k hk => ?_, mul_zero]
    · rw [mul_comm, (monic_X_sub_C _).degree_mul, degree_X_sub_C, card_insert_of_notMem hi, Nat.cast_succ] at hd
      exact (WithBot.add_lt_add_iff_right WithBot.one_ne_bot).1 hd
    · have := hz k (mem_insert_of_mem hk)
      rw [eval_mul, eval_sub, eval_X, eval_C] at this
      exact (apart k (mem_insert_of_mem hk) i (mem_insert_self ..) fun e => hi (e ▸ hk)).mul_right_eq_zero.1 this

theorem natDegree_prod_le_card (T : Finset ι) {f : ι → R[X]} (h : ∀ i, (f i).natDegree ≤ 1) : (∏ i ∈ T, f i).natDegree ≤ #T :=
  (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => h i).trans (by simp))

variable (π : Points H R)

/-- The polynomial of degree under `#M` through the points `m`. -/
def through (M : Finset H) (m : H → R) : R[X] :=
  ∑ j ∈ M, (∏ l ∈ M.erase j, (X - C (π.x l)) * C (Ring.inverse (π.x j - π.x l))) * C (m j)

theorem eval_through (M : Finset H) (m : H → R) (a : R) : (through π M m).eval a = ∑ j ∈ M, π.weight a M j * m j := by
  simp [through, eval_finsetSum, eval_prod, Points.weight]

theorem degree_through (M : Finset H) (m : H → R) : (through π M m).degree < #M := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj => ?_)
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_mul_C_le _ _).trans_lt ?_))
  exact (natDegree_prod_le_card _ fun l => (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _)).trans_lt (card_erase_lt_of_mem hj)

theorem through_point {M : Finset H} (m : H → R) {j : H} (hj : j ∈ M) : (through π M m).eval (π.x j) = m j := by
  rw [eval_through, sum_eq_single_of_mem j hj fun l _ ne => ?_]
  · rw [Points.weight, prod_eq_one fun l hl => Ring.mul_inverse_cancel _ (π.apart _ _ (mem_erase.1 hl).1.symm), one_mul]
  · rw [Points.weight, prod_eq_zero (mem_erase.2 ⟨ne.symm, hj⟩) (by simp), zero_mul]

theorem through_eval {M : Finset H} {g : R[X]} (hd : g.degree < #M) : through π M (fun j => g.eval (π.x j)) = g :=
  sub_eq_zero.1 <| zero_of_roots π.x M (fun i _ k _ => π.apart i k)
    ((degree_sub_le _ _).trans_lt (max_lt (degree_through ..) hd)) fun i hi => by rw [eval_sub, through_point π _ hi, sub_self]

variable {π} [Fintype σ] (S : Slots π σ) {M B : Finset H}

omit [Fintype σ] in
theorem decode_eq (M : Finset H) (m : H → R) (s : σ) : S.decode M m s = (through π M m).eval (S.a s) := (eval_through ..).symm

omit [Fintype σ] in
theorem decode_congr {m m' : H → R} (h : ∀ j ∈ M, m j = m' j) : S.decode M m = S.decode M m' :=
  funext fun _ => sum_congr rfl fun j hj => by rw [h j hj]

omit [Fintype σ] in
theorem decode_add (m m' : H → R) : S.decode M (fun j => m j + m' j) = S.decode M m + S.decode M m' :=
  funext fun _ => by simp [Slots.decode, mul_add, sum_add_distrib]

omit [Fintype σ] in
theorem decode_sub (m m' : H → R) : S.decode M (fun j => m j - m' j) = S.decode M m - S.decode M m' :=
  funext fun _ => by simp [Slots.decode, mul_sub]

omit [Fintype σ] in
theorem decode_sum (T : Finset ι) (c : ι → R) {m : ι → H → R} (h : ∀ i ∈ T, S.decode M (m i) = 0) :
    S.decode M (fun j => ∑ i ∈ T, c i * m i j) = 0 := funext fun s => by
  simp only [Slots.decode, mul_sum, mul_left_comm _ (c _)]
  rw [sum_comm]
  exact sum_eq_zero fun i hi => by rw [← mul_sum]; exact mul_eq_zero_of_right _ (congrFun (h i hi) s)

theorem word_zero {j : H} (hj : j ∈ M) (h : j ∉ B) : S.word M B j = 0 := by
  rw [Slots.word, prod_eq_zero (mem_sdiff.2 ⟨hj, h⟩) (sub_self _), mul_zero]

theorem word_unit {j : H} (h : j ∈ B) : IsUnit (S.word M B j) :=
  (IsUnit.prod_iff.2 fun s _ => by simpa using (S.slot s j).neg).mul
    (IsUnit.prod_iff.2 fun l hl => π.apart _ _ fun e => (mem_sdiff.1 hl).2 (e ▸ h))

/-- The values of `z_B` form a word. -/
theorem decode_word (hB : B ⊆ M) (hc : #B = Fintype.card σ + 1) : S.decode M (S.word M B) = 0 := funext fun s => by
  let z : R[X] := (∏ s, (X - C (S.a s))) * ∏ l ∈ M \ B, (X - C (π.x l))
  have hz : S.word M B = fun j => z.eval (π.x j) := funext fun j => by simp [z, Slots.word, eval_prod]
  have hd : z.degree < #M := by
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
    have := card_sdiff_add_card_eq_card hB
    have a := natDegree_prod_le_card (univ : Finset σ) fun s => natDegree_X_sub_C_le (S.a s)
    have b := natDegree_prod_le_card (M \ B) fun l => natDegree_X_sub_C_le (π.x l)
    rw [card_univ] at a
    omega
  rw [decode_eq, hz, through_eval π hd, eval_mul, eval_prod, prod_eq_zero (mem_univ s) (by simp), zero_mul, Pi.zero_apply]

/-- A word that is zero outside a set of at most `κ` preparers is zero. -/
theorem word_eq_zero {u : H → R} (hu : S.decode M u = 0) {O : Finset H} (hO : #O ≤ Fintype.card σ)
    (hz : ∀ j ∈ M, j ∉ O → u j = 0) {j : H} (hj : j ∈ M) : u j = 0 := by
  rw [← through_point π u hj, zero_of_roots (Sum.elim S.a π.x) (univ.disjSum (M \ O)) ?_ (g := through π M u) ?_ ?_, eval_zero]
  · rintro (i | i) - (k | k) - ne
    · exact S.apart i k fun e => ne (e ▸ rfl)
    · exact S.slot i k
    · simpa using (S.slot k i).neg
    · exact π.apart i k fun e => ne (e ▸ rfl)
  · refine (degree_through π M u).trans_le (Nat.cast_le.2 ?_)
    have := le_card_sdiff O M
    rw [card_disjSum, card_univ]
    omega
  · rintro (i | i) hi
    · exact (decode_eq ..).symm.trans (congrFun hu i)
    · obtain ⟨a, b⟩ := mem_sdiff.1 (inr_mem_disjSum.1 hi)
      exact (through_point π u a).trans (hz i a b)

variable {F : Finset (Finset H)}

theorem cover_eq (w : Finset H → R) {j : H} (hj : j ∈ M) : S.cover M F w j = ∑ B ∈ F, w B * S.word M B j :=
  sum_filter_of_ne fun B _ ne => by_contra fun h => ne (by rw [word_zero S hj h, mul_zero])

theorem cover_add (w w' : Finset H → R) (j : H) : S.cover M F (w + w') j = S.cover M F w j + S.cover M F w' j := by
  simp [Slots.cover, add_mul, sum_add_distrib]

theorem cover_zero (j : H) : S.cover M F 0 j = 0 := by simp [Slots.cover]

/-- Covers vanish on all slots. -/
theorem decode_cover (hF : ∀ B ∈ F, B ⊆ M ∧ #B = Fintype.card σ + 1) (w : Finset H → R) : S.decode M (S.cover M F w) = 0 :=
  (decode_congr S fun _ hj => cover_eq S w hj).trans (decode_sum S F w fun B hB => decode_word S (hF B hB).1 (hF B hB).2)

/-- With an anchor `O` that has a key with each member of `T`, the covers take each word that is zero outside `O ∪ T`. -/
theorem covers_span (hF : ∀ B ∈ F, B ⊆ M ∧ #B = Fintype.card σ + 1) {O T : Finset H} (hO : #O = Fintype.card σ)
    (hT : ∀ j ∈ T, j ∉ O ∧ insert j O ∈ F) {u : H → R} (hu : S.decode M u = 0) (hz : ∀ j ∈ M, j ∉ O → j ∉ T → u j = 0) :
    ∃ d : Finset H → R, ∀ j ∈ M, S.cover M F d j = u j := by
  let c (j : H) : R := u j * Ring.inverse (S.word M (insert j O) j)
  refine ⟨fun B => ∑ l ∈ T with insert l O = B, c l, fun j hj => sub_eq_zero.1 ?_⟩
  refine word_eq_zero S (u := fun j => S.cover M F _ j - u j) (by rw [decode_sub, hu, decode_cover S hF, sub_zero]) hO.le
    (fun j hj no => sub_eq_zero.2 ?_) hj
  have e : S.cover M F (fun B => ∑ l ∈ T with insert l O = B, c l) j = ∑ l ∈ T, c l * S.word M (insert l O) j := by
    rw [cover_eq S _ hj, ← sum_fiberwise_of_maps_to (g := (insert · O)) fun l hl => (hT l hl).2]
    exact sum_congr rfl fun B _ => by rw [sum_mul]; exact sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]
  have off (l : H) (ne : l ≠ j) : c l * S.word M (insert l O) j = 0 := by
    rw [word_zero S hj (by simp [no, ne.symm]), mul_zero]
  rw [e]
  by_cases t : j ∈ T
  · rw [sum_eq_single_of_mem j t fun l _ => off l, mul_assoc, Ring.inverse_mul_cancel _ (word_unit S (mem_insert_self ..)), mul_one]
  · rw [hz j hj no t, sum_eq_zero fun l hl => off l fun e => t (e ▸ hl)]

end SeedEngine.Proof.Cover
