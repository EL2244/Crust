import Aggregate.Outer.Proof.Fold.Samples
import Aggregate.Outer.Statement.Oracle
open Compressed

open Classical

namespace Aggregate.Iop.Oracle

variable {C V : Type} [Fintype V]

theorem chance_pos_of_mem {A : Set V} {u : V} (h : u ∈ A) : 0 < chance A := by
  unfold chance
  have h1 : 0 < A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr ⟨u, h⟩
  have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  positivity

theorem sum_ite_mem_eq_ncard {R : Type} [Semiring R] (A : Set V) (c : R) :
    ∑ u : V, (if u ∈ A then c else 0) = (A.ncard : R) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card' A]
  congr 3
  ext u
  simp

theorem sum_class_le (A : Set V) {m w t : ℚ} (hA : chance A ≤ m) (ht : 0 ≤ t)
    (hw : 0 < m → 0 < w) (hm : m ≤ t * w) :
    ∑ u : V, (if u ∈ A then 1 / ((Fintype.card V : ℚ) * w) else 0) ≤ t := by
  rw [sum_ite_mem_eq_ncard]
  rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simpa using ht
  have hw' : 0 < w := hw ((chance_pos_of_mem hu).trans_le hA)
  have hV : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
  have : (A.ncard : ℚ) * (1 / ((Fintype.card V : ℚ) * w)) = chance A / w := by
    unfold chance; field_simp
  rw [this, div_le_iff₀ hw']
  exact hA.trans hm

theorem Nums.Ok.r2_nonneg {N : Nums} (hN : N.Ok) : 0 ≤ N.r2 := by
  obtain ⟨-, h1, h2, -⟩ := hN
  linarith

omit [Fintype V] in
theorem card_kind_le (S : System C V) {D : DB C V} {ch : S.Ch} {F : Finset C} (k : Kind)
    (hF : ∀ j ∈ F, j ∈ S.rd D ch) {m : ℕ} (hm : S.count D ch k ≤ m) :
    ((F.filter fun j => S.kind j = k).card : ℚ) ≤ m := by
  have h1 : ((F.filter fun j => S.kind j = k : Finset C) : Set C) ⊆
      {c | c ∈ S.rd D ch ∧ S.kind c = k} := fun c hc => by
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc
    exact ⟨hF c hc.1, hc.2⟩
  have h2 : ((F.filter fun j => S.kind j = k : Finset C) : Set C).encard ≤ m :=
    (Set.encard_mono h1).trans hm
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  exact_mod_cast h2

theorem rows_row {S : System C V} {N : Nums} (hM : Meets S N) (hN : N.Ok) (x : ℚ) (s : ℕ)
    (D' : DB C V) (ch : S.Ch) (F : Finset C) (hx : 1 < x) (hst : ¬ S.ST D') (hb : S.bad D' ch)
    (hF : ∀ j ∈ F, j ∈ S.rd D' ch) :
    ∑ j ∈ F, weight S N x s ch j ≤
      N.κ * x / (x - 1) + x * N.R * s * N.cc + (max (N.β * N.n0 + 1) 4 : ℕ) * s * N.r2 := by
  have hr := hN.r2_nonneg
  obtain ⟨hκ, hc, -, -, -⟩ := hN
  have hA : 0 ≤ N.κ * x / (x - 1) := div_nonneg (mul_nonneg hκ (by linarith)) (by linarith)
  have h1 : 0 ≤ x * s * N.cc := by have : 0 ≤ x := by linarith
                                   positivity
  have h2 : 0 ≤ N.β * s * N.r2 := by positivity
  have h3 : 0 ≤ s * N.r2 := by positivity
  have hterm : ∀ j ∈ F, weight S N x s ch j ≤
      (if j = S.last ch then N.κ * x / (x - 1) else 0) +
      ((if S.kind j = .round then x * s * N.cc else 0) +
        ((if S.kind j = .tree then N.β * s * N.r2 else 0) +
          (if S.kind j = .msgList then s * N.r2 else 0))) := by
    intro j _
    unfold weight
    by_cases hj : j = S.last ch
    · rw [if_pos hj, if_pos hj]
      have : 0 ≤ (if S.kind j = .round then x * s * N.cc else 0) +
          ((if S.kind j = .tree then N.β * s * N.r2 else 0) +
            (if S.kind j = .msgList then s * N.r2 else 0)) := by
        split_ifs <;> linarith
      linarith
    · rw [if_neg hj, if_neg hj]
      cases hk : S.kind j <;> simp
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_add_distrib]
  have hlast : ∑ j ∈ F, (if j = S.last ch then N.κ * x / (x - 1) else 0) ≤ N.κ * x / (x - 1) := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith
  have hsum : ∀ (k : Kind) (c : ℚ), ∑ j ∈ F, (if S.kind j = k then c else 0) =
      ((F.filter fun j => S.kind j = k).card : ℚ) * c := fun k c => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsum, hsum]
  obtain ⟨hR, hrest⟩ := hM.parents D' ch hst hb
  have hround := mul_le_mul_of_nonneg_right (card_kind_le S .round hF hR) h1
  have hmax1 : ((N.β : ℚ) * N.n0 + 1) ≤ (max (N.β * N.n0 + 1) 4 : ℕ) := by
    exact_mod_cast le_max_left _ _
  have hmax2 : (4 : ℚ) ≤ (max (N.β * N.n0 + 1) 4 : ℕ) := by exact_mod_cast le_max_right _ _
  rcases hrest with ⟨ht, hl⟩ | ⟨ht, hl⟩
  · have a := mul_le_mul_of_nonneg_right (card_kind_le S .tree hF ht) h2
    have b := mul_le_mul_of_nonneg_right (card_kind_le S .msgList (m := 1) hF (by exact_mod_cast hl)) h3
    have c := mul_le_mul_of_nonneg_right hmax1 h3
    push_cast at a b
    nlinarith
  · have a := mul_le_mul_of_nonneg_right
      (card_kind_le S .tree (m := 0) hF (by rw [ht]; simp)) h2
    have b := mul_le_mul_of_nonneg_right (card_kind_le S .msgList (m := 4) hF (by exact_mod_cast hl)) h3
    have c := mul_le_mul_of_nonneg_right hmax2 h3
    push_cast at a b
    nlinarith

theorem rows_column {S : System C V} {N : Nums} (hM : Meets S N) (x : ℚ) (s : ℕ)
    (pick : DB C V → S.Ch) (D : DB C V) (j : C) (hx : 1 < x) (hj : D j = none)
    (hs : D.AtMost s) :
    (∀ u, S.Edge D j u (pick (D.put j u)) → 0 < weight S N x s (pick (D.put j u)) j) ∧
    ∑ u : V, (if S.Edge D j u (pick (D.put j u)) then
      1 / (Fintype.card V * weight S N x s (pick (D.put j u)) j) else 0) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hlast := hM.last D j hj
  unfold System.lastChance at hlast
  have hwA : 0 < N.κ → 0 < N.κ * x / (x - 1) := fun h => by positivity
  have hnot : ∀ u ch, S.Edge D j u ch → S.kind j ≠ .round → j ≠ S.last ch := fun u ch he hk h =>
    hk (h ▸ (hM.inside _ ch he.2.1).2.1)
  have hash : ∀ w : ℚ, S.kind j ≠ .round →
      (∀ ch, j ≠ S.last ch → weight S N x s ch j = w) →
      chance {u | ∃ ch, S.Edge D j u ch} ≤ w →
      (∀ u, S.Edge D j u (pick (D.put j u)) → 0 < weight S N x s (pick (D.put j u)) j) ∧
      ∑ u : V, (if S.Edge D j u (pick (D.put j u)) then
        1 / (Fintype.card V * weight S N x s (pick (D.put j u)) j) else 0) ≤ 1 := by
    intro w hk hw hm
    have hw0 : 0 ≤ w := (chance_nonneg _).trans hm
    refine ⟨fun u he => ?_, le_trans (Finset.sum_le_sum fun u _ => ?_)
      (sum_class_le {u | ∃ ch, S.Edge D j u ch} (w := w) hm zero_le_one id (by rw [one_mul]))⟩
    · rw [hw _ (hnot u _ he hk)]
      exact (chance_pos_of_mem (A := {u | ∃ ch, S.Edge D j u ch}) ⟨_, he⟩).trans_le hm
    · by_cases he : S.Edge D j u (pick (D.put j u))
      · rw [if_pos he, if_pos (show u ∈ {u | ∃ ch, S.Edge D j u ch} from ⟨_, he⟩),
          hw _ (hnot u _ he hk)]
      · rw [if_neg he]
        split_ifs
        · positivity
        · exact le_rfl
  cases hk : S.kind j with
  | tree =>
    exact hash _ (by rw [hk]; simp) (fun ch h => by unfold weight; rw [if_neg h, hk])
      (hM.tree D j s hj hs hk)
  | msgList =>
    exact hash _ (by rw [hk]; simp) (fun ch h => by unfold weight; rw [if_neg h, hk])
      (hM.msgList D j s hj hs hk)
  | round =>
    have hin := hM.inner D j s hj hs hk
    have hκ : 0 ≤ N.κ := (chance_nonneg _).trans hlast
    have hsc : 0 ≤ s * N.cc := (chance_nonneg _).trans hin
    have hwB : 0 < s * N.cc → 0 < x * s * N.cc := fun h => by rw [mul_assoc]; positivity
    have hA := sum_class_le {u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j}
      (w := N.κ * x / (x - 1)) (t := (x - 1) / x) hlast (by positivity) hwA
      (le_of_eq (by field_simp))
    have hB := sum_class_le {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j}
      (w := x * s * N.cc) (t := 1 / x) hin (by positivity) hwB (le_of_eq (by field_simp))
    have hA0 : 0 ≤ 1 / ((Fintype.card V : ℚ) * (N.κ * x / (x - 1))) := by positivity
    have hB0 : 0 ≤ 1 / ((Fintype.card V : ℚ) * (x * s * N.cc)) := by
      rw [mul_assoc x]; positivity
    refine ⟨fun u he => ?_, ?_⟩
    · unfold weight
      by_cases hl : j = S.last (pick (D.put j u))
      · rw [if_pos hl]
        exact hwA ((chance_pos_of_mem (A := {u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j})
          ⟨_, he, hl.symm⟩).trans_le hlast)
      · rw [if_neg hl, hk]
        exact hwB ((chance_pos_of_mem (A := {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j})
          ⟨_, he, fun h => hl h.symm⟩).trans_le hin)
    · have hone : (x - 1) / x + 1 / x = 1 := by field_simp; ring
      refine le_trans ?_ ((add_le_add hA hB).trans hone.le)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases he : S.Edge D j u (pick (D.put j u))
      · rw [if_pos he]
        unfold weight
        by_cases hl : j = S.last (pick (D.put j u))
        · rw [if_pos hl, if_pos (show u ∈ {u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j} from
            ⟨_, he, hl.symm⟩)]
          split_ifs <;> linarith
        · rw [if_neg hl, hk, if_pos (show u ∈ {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j} from
            ⟨_, he, fun h => hl h.symm⟩)]
          split_ifs <;> linarith
      · rw [if_neg he]
        split_ifs <;> linarith

theorem rows_clashes {S : System C V} {N : Nums} (hM : Meets S N) (hN : N.Ok) (D : DB C V) (j : C)
    (s : ℕ) (hs : D.AtMost s) :
    chance {u | ∃ c v, D c = some v ∧ S.label c = S.label j ∧ S.key c v = S.key j u} ≤
      s * N.r2 := by
  have hfin : {c | D c ≠ none}.Finite := Set.finite_of_encard_le_coe hs
  have hcard : (hfin.toFinset.card : ℚ) ≤ s := by
    have h : {c | D c ≠ none}.encard ≤ s := hs
    rw [hfin.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  refine le_trans (chance_le_card_mul hfin.toFinset
    (fun c => {u | ∃ v, D c = some v ∧ S.key c v = S.key j u}) (p := N.r2) ?_ ?_)
    (mul_le_mul_of_nonneg_right hcard hN.r2_nonneg)
  · rintro u ⟨c, v, hc, -, hk⟩
    exact ⟨c, by simp [hc], v, hc, hk⟩
  · intro c hc
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hfin.mem_toFinset.mp hc)
    refine le_trans (chance_mono ?_) (hM.keys j (S.key c v))
    rintro u ⟨v', hv', hk⟩
    rw [hv] at hv'
    cases hv'
    exact hk.symm

omit [Fintype V] in
theorem rows_clashParents (S : System C V) (D' : DB C V) (h : S.ST D') :
    Set.encard {j | ¬ S.ST (D'.drop j)} ≤ 2 := by
  obtain ⟨c, c', u, u', hne, hc, hc', hl, hk⟩ := h
  rw [← Set.encard_pair hne]
  refine Set.encard_mono fun j hj => ?_
  by_contra hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
  refine hj ⟨c, c', u, u', hne, ?_, ?_, hl, hk⟩
  · unfold DB.drop; rw [Function.update_of_ne (Ne.symm hmem.1), hc]
  · unfold DB.drop; rw [Function.update_of_ne (Ne.symm hmem.2), hc']

theorem define_rows : RowsStmt := fun _ _ _ S _ hM hN =>
  ⟨fun x s D' ch F => rows_row hM hN x s D' ch F,
    fun x s pick D j => rows_column hM x s pick D j,
    fun D j s _ hs => rows_clashes hM hN D j s hs, rows_clashParents S⟩

end Aggregate.Iop.Oracle
