import RobustTools.Statement.Words
import SeedEngine.Proof.CoversWords
import SeedEngine.Proof.SharingTools
/-! Words as values of one polynomial: their form, the values that are free, and the span of a hidden family. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Polynomial
open SeedEngine (Points Sets Slots lagrange Interp.through)
open SeedEngine.Proof (Cover.through)
open SeedEngine.Proof.Cover (through_eval through_point degree_through natDegree_prod_le_card decode_eq)

namespace Word
section Nodes
variable {ι R : Type} [CommRing R] (x : ι → R) (A : Finset ι)

theorem degree_nodes (y : ι → R) : (Interp.through x A y).degree < #A := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp [Interp.through]
  · have := SeedEngine.Interp.natDegree_through x A y
    have := h.card_pos
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))

/-- A Lagrange sum over more nodes than the degree gives the value of a polynomial. -/
theorem lagrange_eq (apart : ∀ i ∈ A, ∀ k ∈ A, i ≠ k → IsUnit (x i - x k)) {g : R[X]} (hd : g.degree < #A) {v : ι → R}
    (hv : ∀ u ∈ A, v u = g.eval (x u)) (z : R) : lagrange x A v z = g.eval z := by
  rw [sub_eq_zero.1 (SeedEngine.Interp.eq_zero_of_degree_lt x A apart (g - Interp.through x A v)
    ((degree_sub_le _ _).trans_lt (max_lt hd (degree_nodes ..))) fun i hi => by
      rw [eval_sub, SeedEngine.Interp.eval_through_node x A apart v hi, hv i hi, sub_self]), SeedEngine.Interp.eval_through]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem exists_nodes (apart : ∀ i ∈ A, ∀ k ∈ A, i ≠ k → IsUnit (x i - x k)) (y : ι → R) :
    ∃ g : R[X], g.degree < #A ∧ ∀ u ∈ A, g.eval (x u) = y u :=
  ⟨_, degree_nodes x A y, fun _ hu => SeedEngine.Interp.eval_through_node x A apart y hu⟩

theorem lagrange_congr {v v' : ι → R} (h : ∀ u ∈ A, v u = v' u) (z : R) : lagrange x A v z = lagrange x A v' z :=
  sum_congr rfl fun u hu => by rw [h u hu]
end Nodes

variable {H R S : Type} [CommRing R] {π : Points H R} (T : Slots π S) {f : ℕ} {C P E : Finset H} {σ : Finset S} {w : H → R}

/-- Slots and points of holders are apart. -/
theorem apart (A : Finset (S ⊕ H)) : ∀ i ∈ A, ∀ k ∈ A, i ≠ k → IsUnit (Sum.elim T.a π.x i - Sum.elim T.a π.x k) := by
  rintro (i | i) - (k | k) - ne
  · exact T.apart i k fun e => ne (e ▸ rfl)
  · exact T.slot i k
  · exact (T.slot k).symm i
  · exact π.apart i k fun e => ne (e ▸ rfl)

theorem decode_congr {m m' : H → R} (h : ∀ j ∈ P, m j = m' j) (s : S) : T.decode P m s = T.decode P m' s :=
  sum_congr rfl fun j hj => by rw [h j hj]

theorem decode_poly {g : R[X]} (hd : g.degree < #P) (h : ∀ j ∈ P, w j = g.eval (π.x j)) (s : S) : T.decode P w s = g.eval (T.a s) := by
  rw [decode_congr T h, decode_eq, through_eval π hd]

/-- Words are the values of the polynomials of degree under `|P|` with these zeros. -/
theorem isWord_iff : IsWord T P σ C w ↔ ∃ g : R[X], g.degree < #P ∧ (∀ s ∈ σ, g.eval (T.a s) = 0) ∧
    (∀ l ∈ C ∩ P, g.eval (π.x l) = 0) ∧ ∀ j ∈ P, w j = g.eval (π.x j) :=
  ⟨fun h => ⟨Cover.through π P w, degree_through .., fun s hs => (decode_eq ..).symm.trans (h.1 s hs),
      fun l hl => (through_point π w (mem_inter.1 hl).2).trans (h.2 l hl), fun _ hj => (through_point π w hj).symm⟩,
    fun ⟨_, hd, h1, h2, h3⟩ => ⟨fun s hs => (decode_poly T hd h3 s).trans (h1 s hs), fun l hl => (h3 l (mem_inter.1 hl).2).trans (h2 l hl)⟩⟩

theorem isWord_congr {w' : H → R} (h : ∀ j ∈ P, w j = w' j) (k : IsWord T P σ C w) : IsWord T P σ C w' :=
  ⟨fun s hs => (decode_congr T h s).symm.trans (k.1 s hs), fun l hl => (h l (mem_inter.1 hl).2).symm.trans (k.2 l hl)⟩

theorem card_nodes (hE : E ⊆ P \ C) : #(σ.disjSum (C ∩ P ∪ E)) = #σ + #(C ∩ P) + #E := by
  rw [card_disjSum, card_union_of_disjoint (disjoint_right.2 fun l hl k => (mem_sdiff.1 (hE hl)).2 (mem_inter.1 k).1), add_assoc]

/-- Values on up to `D` honest senders extend to a word. -/
theorem free (hE : E ⊆ P \ C) (h : #E ≤ room P σ C) (y : H → R) : ∃ w, IsWord T P σ C w ∧ ∀ l ∈ E, w l = y l := by
  rcases E.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, ⟨fun s _ => by simp [Slots.decode], fun _ _ => rfl⟩, by simp⟩
  obtain ⟨g, hd, node⟩ := exists_nodes _ (σ.disjSum (C ∩ P ∪ E)) (apart T _) (Sum.elim (0 : S → R) fun l => if l ∈ C then 0 else y l)
  refine ⟨fun j => g.eval (π.x j), (isWord_iff T).2 ⟨g, hd.trans_le (Nat.cast_le.2 ?_),
    fun s hs => node (.inl s) (inl_mem_disjSum.2 hs), fun l hl => ?_, fun _ _ => rfl⟩, fun l hl => ?_⟩
  · have := ne.card_pos
    rw [card_nodes hE]; unfold room at h; omega
  · exact (node (.inr l) (inr_mem_disjSum.2 (mem_union_left _ hl))).trans (if_pos (mem_inter.1 hl).1)
  · exact (node (.inr l) (inr_mem_disjSum.2 (mem_union_right _ hl))).trans (if_neg (mem_sdiff.1 (hE hl)).2)

/-- A polynomial of degree under `|P|` follows from the slots, the corrupt senders and `D` honest ones. -/
theorem extend_eq (hE : E ⊆ P \ C) (h : room P σ C ≤ #E) {g : R[X]} (hd : g.degree < #P) {τ : S → R} {y : H → R}
    (h1 : ∀ s ∈ σ, τ s = g.eval (T.a s)) (h2 : ∀ l ∈ C ∩ P ∪ E, y l = g.eval (π.x l)) (j : H) :
    extend T σ τ (C ∩ P ∪ E) y j = g.eval (π.x j) := by
  refine lagrange_eq _ _ (apart T _) (hd.trans_le (Nat.cast_le.2 ?_)) ?_ _
  · rw [card_nodes hE]; unfold room at h; omega
  · rintro (s | l) hu
    · exact h1 s (inl_mem_disjSum.1 hu)
    · exact h2 l (inr_mem_disjSum.1 hu)

theorem mem_of_node (hE : E ⊆ P \ C) {l : H} (hl : l ∈ C ∩ P ∪ E) : l ∈ P :=
  (mem_union.1 hl).elim (fun k => (mem_inter.1 k).2) fun k => (mem_sdiff.1 (hE k)).1

/-- The values of `D` honest senders fix a word. -/
theorem fixed (hE : E ⊆ P \ C) (h : room P σ C ≤ #E) (k : IsWord T P σ C w) {j : H} (hj : j ∈ P) :
    w j = extend T σ 0 (C ∩ P ∪ E) w j := by
  obtain ⟨g, hd, h1, -, h3⟩ := (isWord_iff T).1 k
  rw [extend_eq (τ := 0) T hE h hd (fun s hs => (h1 s hs).symm) fun l hl => h3 l (mem_of_node hE hl), h3 j hj]

theorem extend_congr {τ : S → R} {y y' : H → R} (h : ∀ l ∈ E, y l = y' l) (j : H) : extend T σ τ E y j = extend T σ τ E y' j := by
  refine lagrange_congr _ _ ?_ _
  rintro (s | l) hu
  · rfl
  · exact h l (inr_mem_disjSum.1 hu)

/-- Two words that agree on `D` honest senders agree. -/
theorem unique {w' : H → R} (hE : E ⊆ P \ C) (h : room P σ C ≤ #E) (k : IsWord T P σ C w) (k' : IsWord T P σ C w')
    (e : ∀ l ∈ E, w l = w' l) {j : H} (hj : j ∈ P) : w j = w' j := by
  rw [fixed T hE h k hj, fixed T hE h k' hj]
  exact extend_congr T (fun l hl => (mem_union.1 hl).elim (fun c => (k.2 l c).trans (k'.2 l c).symm) (e l)) j

/-! ## Words from streams -/

variable [Fintype H] (P σ)
/-- `z_U` and `r_U` as polynomials. -/
def zPoly (U : Finset H) : R[X] := (∏ s ∈ σ, (X - Polynomial.C (T.a s))) * ∏ u ∈ U ∩ P, (X - Polynomial.C (π.x u))
def rPoly (c : Coeffs H R) (d : ℕ) : R[X] := ∑ i with i.val < d, Polynomial.C (c i) * X ^ i.val
/-- The polynomial on which the words of all senders lie. -/
def poly (r : Sets H f → Coeffs H R) : R[X] := ∑ U, zPoly T P σ U.1 * rPoly (r U) (room P σ U.1)
variable {P σ}

omit [Fintype H] in
theorem eval_zPoly (U : Finset H) (z : R) : (zPoly T P σ U).eval z = zeros T P σ U z := by simp [zPoly, zeros, eval_prod]

theorem eval_rPoly (c : Coeffs H R) (d : ℕ) (z : R) : (rPoly c d).eval z = ∑ i with i.val < d, c i * z ^ i.val := by
  simp [rPoly, eval_finsetSum]

theorem degree_rPoly (c : Coeffs H R) (d : ℕ) : (rPoly c d).degree < d :=
  (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun _ hi =>
    (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 (mem_filter.1 hi).2))

/-- Each polynomial of degree under `d ≤ N` comes from some coefficients. -/
theorem rPoly_coeff {q : R[X]} {d : ℕ} (hq : q.degree < d) (hd : d ≤ Fintype.card H) : rPoly (fun i : Fin (Fintype.card H) => q.coeff i) d = q := by
  ext n
  rw [rPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : n < d
  · rw [sum_eq_single_of_mem (⟨n, h.trans_le hd⟩ : Fin _) (mem_filter.2 ⟨mem_univ _, h⟩) fun i _ ne => if_neg fun e => ne (Fin.ext e.symm), if_pos rfl]
  · rw [coeff_eq_zero_of_degree_lt (hq.trans_le (Nat.cast_le.2 (not_lt.1 h)))]
    exact sum_eq_zero fun i hi => if_neg fun e : n = i.val => h (e ▸ (mem_filter.1 hi).2)

theorem degree_poly (r : Sets H f → Coeffs H R) : (poly T P σ r).degree < #P := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun U _ => ?_)
  by_cases z : rPoly (r U) (room P σ U.1) = 0
  · rw [z, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
  have a := (natDegree_lt_iff_degree_lt z).2 (degree_rPoly (r U) (room P σ U.1))
  have b := natDegree_prod_le_card σ fun s => natDegree_X_sub_C_le (T.a s)
  have c := natDegree_prod_le_card (U.1 ∩ P) fun l => natDegree_X_sub_C_le (π.x l)
  have d : (zPoly T P σ U.1).natDegree ≤ _ := natDegree_mul_le
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  unfold room at a ⊢
  omega

omit [Fintype H] in
theorem zeros_mem {U : Finset H} {j : H} (hU : j ∈ U) (hj : j ∈ P) : zeros T P σ U (π.x j) = 0 := by
  rw [zeros, prod_eq_zero (mem_inter.2 ⟨hU, hj⟩) (sub_self _), mul_zero]

omit [Fintype H] in
theorem zeros_unit {U : Finset H} {j : H} (hU : j ∉ U) : IsUnit (zeros T P σ U (π.x j)) :=
  (IsUnit.prod_iff.2 fun s _ => (T.slot s).symm j).mul (IsUnit.prod_iff.2 fun _ hl => π.apart _ _ fun e => hU (e ▸ (mem_inter.1 hl).1))

theorem word_eq (r : Sets H f → Coeffs H R) {j : H} (hj : j ∈ P) : word T P σ r j = (poly T P σ r).eval (π.x j) := by
  rw [word, sum_filter, poly, eval_finsetSum]
  refine sum_congr rfl fun U _ => ?_
  rw [eval_mul, eval_zPoly, eval_rPoly]
  split_ifs with h
  · rw [zeros_mem T h hj, zero_mul]
  · rfl

theorem piece_add (r r' : Sets H f → Coeffs H R) (j U) : wordPiece T P σ (r + r') j U = wordPiece T P σ r j U + wordPiece T P σ r' j U := by
  simp [wordPiece, add_mul, mul_add, sum_add_distrib]

theorem word_add (r r' : Sets H f → Coeffs H R) (j) : word T P σ (r + r') j = word T P σ r j + word T P σ r' j := by
  simp [word, piece_add, sum_add_distrib]

theorem word_zero (j) : word T P σ (0 : Sets H f → Coeffs H R) j = 0 := by simp [word, wordPiece]

theorem word_congr {r r' : Sets H f → Coeffs H R} {j : H} (h : ∀ U : Sets H f, j ∉ U.1 → r U = r' U) : word T P σ r j = word T P σ r' j :=
  sum_congr rfl fun U hU => by rw [wordPiece, wordPiece, h U (mem_filter.1 hU).2]

omit [Fintype H] in
theorem only_add {A : Type} [AddMonoid A] (F : Finset (Sets H f)) (p p' : Sets H f → A) : only F (p + p') = only F p + only F p' :=
  funext fun U => by simp only [only, Pi.add_apply]; split_ifs <;> simp

omit [Fintype H] in
theorem only_zero {A : Type} [Zero A] (F : Finset (Sets H f)) : only F (0 : Sets H f → A) = 0 := funext fun U => by simp [only]

theorem isWord_word (r : Sets H f → Coeffs H R) : IsWord T P σ ∅ (word T P σ r) :=
  (isWord_iff T).2 ⟨poly T P σ r, degree_poly T r, fun s hs => by
    rw [poly, eval_finsetSum]
    exact sum_eq_zero fun U _ => by rw [eval_mul, eval_zPoly, zeros, prod_eq_zero hs (sub_self _), zero_mul, zero_mul],
    by simp, fun _ => word_eq T r⟩

/-- The part of a family whose sets hold `C` is zero on `C`. -/
theorem isWord_only {F : Finset (Sets H f)} (hF : ∀ U ∈ F, C ⊆ U.1) (r : Sets H f → Coeffs H R) : IsWord T P σ C (word T P σ (only F r)) :=
  ⟨(isWord_word T _).1, fun l hl => (word_congr T (r' := 0) fun U hU => if_neg fun k => hU (hF U k (mem_inter.1 hl).1)).trans (word_zero T l)⟩

/-- The part of the word from the family `F`, as an additive map of the streams. -/
def hom (P : Finset H) (σ : Finset S) (F : Finset (Sets H f)) (j : H) : (Sets H f → Coeffs H R) →+ R where
  toFun r := word T P σ (only F r) j
  map_zero' := by rw [only_zero, word_zero]
  map_add' r r' := by rw [only_add, word_add]

/-- One set gives a word with any value at `e` and zeros on the rest of `E`. -/
theorem single {F : Finset (Sets H f)} {U : Sets H f} (hU : U ∈ F) (hC : C ⊆ U.1) (hE : E ⊆ P \ C) (h : #E = room P σ C) {e : H} (he : e ∈ E)
    (out : e ∉ U.1) (sub : (U.1 ∩ P) \ C ⊆ E) (δ : R) :
    ∃ r, word T P σ (only F r) e = δ ∧ ∀ l ∈ E.erase e, word T P σ (only F r) l = 0 := by
  let q : R[X] := ∏ l ∈ E.erase e \ U.1, (X - Polynomial.C (π.x l))
  have unit : IsUnit (zeros T P σ U.1 (π.x e) * q.eval (π.x e)) := (zeros_unit T out).mul (by
    rw [eval_prod]
    exact IsUnit.prod_iff.2 fun l hl => by simpa using π.apart _ _ (mem_erase.1 (mem_sdiff.1 hl).1).1.symm)
  let c := δ * Ring.inverse (zeros T P σ U.1 (π.x e) * q.eval (π.x e))
  have hq : (Polynomial.C c * q).degree < room P σ U.1 := by
    have a : q.natDegree ≤ _ := natDegree_prod_le_card (E.erase e \ U.1) fun l => natDegree_X_sub_C_le (π.x l)
    have b : #(E.erase e \ U.1) + #((U.1 ∩ P) \ C) ≤ #(E.erase e) := by
      rw [← card_union_of_disjoint (disjoint_left.2 fun l hl k => (mem_sdiff.1 hl).2 (mem_inter.1 (mem_sdiff.1 k).1).1)]
      exact card_le_card (union_subset sdiff_subset fun l k =>
        mem_erase.2 ⟨fun z => out (z ▸ (mem_inter.1 (mem_sdiff.1 k).1).1), sub k⟩)
    have c : #((U.1 ∩ P) \ C) + #(C ∩ P) = #(U.1 ∩ P) := by
      rw [← card_sdiff_add_card_inter (U.1 ∩ P) C]
      congr 2; ext l; simp only [mem_inter]; exact ⟨fun k => ⟨⟨hC k.1, k.2⟩, k.1⟩, fun k => ⟨k.2, k.1.2⟩⟩
    have d := card_erase_of_mem he
    have := card_pos.2 ⟨e, he⟩
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_C_mul_le _ _).trans_lt ?_))
    unfold room at h ⊢
    omega
  have val (l : H) (hl : l ∈ E) : word T P σ (only F (Pi.single U fun i : Fin (Fintype.card H) => (Polynomial.C c * q).coeff i)) l =
      c * (zeros T P σ U.1 (π.x l) * q.eval (π.x l)) := by
    rw [word_eq T _ (mem_sdiff.1 (hE hl)).1, poly, sum_eq_single U (fun V _ ne => by simp [only, ne, rPoly]) (by simp), only, if_pos hU,
      Pi.single_eq_same, rPoly_coeff hq (by have := card_le_univ P; unfold room; omega), eval_mul, eval_zPoly, eval_mul, eval_C]
    ring
  refine ⟨_, by rw [val e he, mul_assoc, Ring.inverse_mul_cancel _ unit, mul_one], fun l hl => ?_⟩
  rw [val l (mem_of_mem_erase hl)]
  by_cases k : l ∈ U.1
  · rw [zeros_mem T k (mem_sdiff.1 (hE (mem_of_mem_erase hl))).1, zero_mul, mul_zero]
  · rw [eval_prod, prod_eq_zero (mem_sdiff.2 ⟨hl, k⟩) (by simp), mul_zero, mul_zero]

omit [Fintype H] in
/-- A family that spans has a set without any given holder outside `D`. -/
theorem exists_set {D W : Finset H} (hD : D ⊆ W) (hW : #W = f + 1) (hc : #D ≤ f) {e : H} (he : e ∉ D) :
    ∃ U : Sets H f, D ⊆ U.1 ∧ U.1 ⊆ W ∧ e ∉ U.1 := by
  obtain ⟨U, h1, h2, h3⟩ := exists_subsuperset_card_eq (s := D) (t := W.erase e) (n := f) (subset_erase.2 ⟨hD, he⟩) hc
    (by have := pred_card_le_card_erase (s := W) (a := e); omega)
  exact ⟨⟨U, h3⟩, h1, h2.trans (erase_subset _ _), fun k => by simpa using h2 k⟩

/-- A hidden family gives each word that is zero on `C`. -/
theorem span {F : Finset (Sets H f)} (hF : Hides C F) (hP : 2 * f + #σ ≤ #P) (k : IsWord T P σ C w) :
    ∃ r, ∀ j ∈ P, word T P σ (only F r) j = w j := by
  obtain ⟨hc, hs, W, hW, cW, all⟩ := hF
  obtain ⟨E, hE, cE, big⟩ : ∃ E ⊆ P \ C, #E = room P σ C ∧ (E = ∅ ∨ (W \ C) ∩ P ⊆ E) := by
    by_cases z : room P σ C = 0
    · exact ⟨∅, empty_subset _, by simp [z], .inl rfl⟩
    have a := card_le_card (inter_subset_left (s₁ := W \ C) (s₂ := P))
    have b := card_le_card (inter_subset_left (s₁ := C) (s₂ := P))
    have c := card_sdiff_add_card_inter P C
    rw [card_sdiff_of_subset hW] at a
    rw [inter_comm] at c
    obtain ⟨E, h1, h2, h3⟩ := exists_subsuperset_card_eq (s := (W \ C) ∩ P) (t := P \ C) (n := room P σ C)
      (fun l hl => by simp only [mem_inter, mem_sdiff] at hl ⊢; tauto) (by unfold room at z ⊢; omega) (by unfold room; omega)
    exact ⟨E, h2, h3, .inr h1⟩
  have one (e : H) (he : e ∈ E) : ∃ r, word T P σ (only F r) e = w e ∧ ∀ l ∈ E.erase e, word T P σ (only F r) l = 0 := by
    obtain ⟨U, h1, h2, h3⟩ := exists_set hW cW hc (mem_sdiff.1 (hE he)).2
    refine single T (all U h1 h2) h1 hE cE he h3 (fun l hl => big.resolve_left (ne_empty_of_mem he) ?_) _
    simp only [mem_inter, mem_sdiff] at hl ⊢
    exact ⟨⟨h2 hl.1.1, hl.2⟩, hl.1.2⟩
  choose! r h1 h2 using one
  refine ⟨∑ e ∈ E, r e, fun j hj => unique T hE cE.ge (isWord_only T hs _) k (fun l hl => ?_) hj⟩
  exact (map_sum (hom T P σ F l) r E).trans ((sum_eq_single_of_mem l hl fun e he ne => h2 e he l (mem_erase.2 ⟨ne.symm, hl⟩)).trans (h1 l hl))

/-- Hidden streams give any values on up to `D` honest senders. -/
theorem reach {F : Finset (Sets H f)} (hF : Hides C F) (hP : 2 * f + #σ ≤ #P) (hE : E ⊆ P \ C) (h : #E ≤ room P σ C) (y : H → R) :
    ∃ r, ∀ l ∈ E, word T P σ (only F r) l = y l := by
  obtain ⟨w, k, e⟩ := free T hE h y
  obtain ⟨r, hr⟩ := span T hF hP k
  exact ⟨r, fun l hl => (hr l (mem_sdiff.1 (hE hl)).1).trans (e l hl)⟩

/-- Hidden streams move the word of one honest sender by `δ` and keep those of fewer than `D` others. -/
theorem move {F : Finset (Sets H f)} (hF : Hides C F) (hP : 2 * f + #σ ≤ #P) (hE : E ⊆ P \ C) {j : H} (hj : j ∈ (P \ C) \ E)
    (h : #E < room P σ C) (δ : R) : ∃ r, word T P σ (only F r) j = δ ∧ ∀ l ∈ E, word T P σ (only F r) l = 0 := by
  obtain ⟨a, b⟩ := mem_sdiff.1 hj
  obtain ⟨r, hr⟩ := reach T hF hP (insert_subset a hE) (by rw [card_insert_of_notMem b]; exact h) (Pi.single j δ)
  exact ⟨r, (hr j (mem_insert_self ..)).trans (Pi.single_eq_same ..),
    fun l hl => (hr l (mem_insert_of_mem hl)).trans (Pi.single_eq_of_ne (fun e : l = j => b (e ▸ hl)) _)⟩
end Word

theorem wordForm : WordForm := fun _ _ _ _ _ π T _ P σ r r' =>
  ⟨funext (Word.word_add T r r'), Word.isWord_word T r, fun j => ⟨Word.word_congr T, fun l h => by
    unfold wordPoint
    rw [π.point_eq_sum, π.point_eq_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases a : j ∈ U.1
    · rw [Points.phi, prod_eq_zero a (by rw [sub_self (π.x j), Ring.inverse_zero, mul_zero]), mul_zero, mul_zero]
    by_cases b : l ∈ U.1
    · rw [π.phi_mem _ b, mul_zero, mul_zero]
    · rw [wordPiece, wordPiece, h U a b], by
    refine (Points.Shares.sum univ fun U _ => ((Points.Shares.phi π (π.x j) (π.x j) _ U.1).mono U.2.le).const_mul
      (wordPiece T P σ r j U)).congr (fun l _ => (π.point_eq_sum ..).symm) ?_
    rw [word, sum_filter]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with a
    · rw [π.phi_mem _ a, mul_zero]
    · rw [π.phi_self a, mul_one]⟩⟩

theorem wordSpan : WordSpan := fun _ _ _ _ _ _ T _ _ _ _ _ hF hP _ =>
  ⟨Word.span T hF hP, fun ⟨r, h⟩ => Word.isWord_congr T h (Word.isWord_only T hF.2.1 r)⟩

theorem wordFree : WordFree := fun _ _ _ _ _ _ T _ _ _ _ hE _ => ⟨Word.free T hE, fun h _ k _ hj => Word.fixed T hE h k hj⟩

end RobustTools.Proof
