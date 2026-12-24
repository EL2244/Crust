import Aggregate.Decoder.Proof.Coordinates
import Aggregate.Decoder.Proof.Interpolation
import Aggregate.Decoder.Statement.Routine
import Aggregate.Outer.Proof.Decoder.Top
open Aggregate.Iop.Decoder Aggregate.Iop.Fields

/-! # The routine is the decoder: proof -/

open Polynomial Finset Classical

namespace Aggregate.Decode
open Aggregate.Iop Aggregate.Iop.Decoder Aggregate.Iop.RootSearch Aggregate.Counted

section General
variable {K : Type} [Field K] {N : ℕ}

theorem horner_eq (x : K) (p : List K) : (horner x p).val = (ofPath p).eval x ∧ (horner x p).cost = p.length := by
  induction p with
  | nil => simp [horner, ofPath_nil]
  | cons a p ih => simp [horner, ofPath_cons, ih]

variable [DecidableEq K]
/-- A listed candidate stands for the polynomial p. -/
def Shows (xs y : Fin N → K) (u : List K × List Bool) (p : K[X]) : Prop :=
  (∀ j, u.1.getD j 0 = coord j p) ∧ u.2 = (List.finRange N).map fun r => decide (p.eval (xs r) = y r)
/-- A kept entry stands for the tuple P. -/
def Keeps (xs : Fin N → K) (w : ℕ → Fin N → K) {t : ℕ} (u : List (List K) × List Bool) (P : Fin t → K[X]) : Prop :=
  u.1.length = t ∧ (∀ (i : Fin t) j, (u.1.getD i []).getD j 0 = coord j (P i)) ∧
    u.2 = (List.finRange N).map fun r => decide (∀ i : Fin t, (P i).eval (xs r) = w i r)

theorem joined_keeps (xs : Fin N → K) (a : ℕ) (w : ℕ → Fin N → K) (R : List (List (List K × List Bool)))
    (C : ℕ → List K[X]) (t : ℕ) (h : ∀ i < t, List.Forall₂ (Shows xs (w i)) (R.getD i []) (C i)) :
    List.Forall₂ (Keeps xs w) (joined N a R t) (joinList xs a w C t) := by
  induction t with
  | zero => exact .cons ⟨rfl, fun i => i.elim0, by simp⟩ .nil
  | succ t ih =>
    refine List.rel_filter ?_ (List.rel_flatMap (ih fun i hi => h i (by omega)) fun u P hu => ?_)
    · rintro u P ⟨-, -, e⟩
      simp only [e, decide_eq_true_eq, List.count, List.countP_map, Function.comp_def, beq_true]
      congr!
    · refine List.rel_map (fun p q hp => ⟨by simp [hu.1], fun i j => ?_, ?_⟩) (h t (by omega))
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.val_last, Fin.snoc_last, ← hp.1 j]
          rw [List.getD_append_right _ _ _ _ hu.1.le, hu.1, Nat.sub_self, List.getD_cons_zero]
        · simp only [Fin.val_castSucc, Fin.snoc_castSucc, ← hu.2.1 i j]
          rw [List.getD_append _ _ _ _ (hu.1 ▸ i.2)]
      · simp only [hu.2.2, hp.2, List.zipWith_map, List.zipWith_self, Fin.forall_fin_succ', Fin.snoc_castSucc,
          Fin.snoc_last, Fin.val_castSucc, Fin.val_last, Bool.decide_and]

theorem tableOf_eq {xs : Fin N → K} {w : ℕ → Fin N → K} {n k : ℕ} {u} {P : Fin (2 ^ k) → K[X]} (h : Keeps xs w u P) :
    tableOf n u.1 = tupleTable n k P := by
  funext i
  unfold tableOf tupleTable
  split_ifs with hi
  · exact h.2.1 ⟨_, hi⟩ _
  · rw [List.getD_eq_default _ _ (h.1.le.trans (not_lt.1 hi)), List.getD_nil]
end General

theorem listDecode_ok {mu l c gates} (h : Priced mu l c gates) {ok : (ℕ → Fields.K) → Prop} {f}
    (hw : ∃ W ∈ Candidates cm mu l f, ok W) : ok (listDecode mu l c gates ok f) := by
  rw [listDecode, if_pos h]
  obtain ⟨⟨f1, f2, f3, f4, f5, -⟩, h1, h2, -⟩ := h
  exact (ext_gs _ _ mu _ _ _ l _ ok f cm_injOn_rows f1 f2 f3 f4 f5 h1
    (Koetter.koetter_of Decoder.interp _ _ _ _ _ _ _ h2)).2.1 hw

variable (hRun : Interp.RunStmt) (hCost : Interp.CostStmt) (hS : Roots.SearchStmt) (hSame : Roots.SameStmt)
  (hP : Roots.PinnedStmt) (rows_eq : ∀ Q : Fields.K[X][X], Roots.ofRows (Roots.rows Q) = Q)
include hRun hCost hS hSame hP rows_eq

theorem candidates_eq {N D n m B M : ℕ} {xs : Fin N → Fields.K} (hD : D + 1 ≤ 2 ^ n) (hc : conditions N m < unknowns D B M)
    (y : Fin N → Fields.K) : let run := candidates (List.ofFn β) xs D n (m, B, M) y
    List.Forall₂ (Shows xs y) run.val (candList D (Koetter.koetter xs D m B M) y) ∧
      run.cost ≤ 4 * (B + 1) * unknowns D B M * conditions N m + (D + 1) * B * (B + 1) ^ 2 * (M + 4097) +
        B * N * (D + 1) := by
  intro run
  have hs := Koetter.koetter_of Decoder.interp _ _ D m B M xs hc
  by_cases h0 : y = 0
  · subst h0
    simp only [run, candidates, candList, Pi.zero_apply, implies_true, if_true, val_pure, cost_pure]
    exact ⟨.cons ⟨by simp, by simp⟩ .nil, Nat.zero_le _⟩
  have h1 : ¬ ∀ r, y r = 0 := fun h => h0 (funext h)
  obtain ⟨e, len, -⟩ := (hRun _ N D m B M xs y).1
  set L := (Interp.solve xs y D m B M).val with hL
  set Q := Koetter.koetter xs D m B M y with hQ
  have eQ : Roots.ofRows L = Q := e
  have ne : Roots.ofRows L ≠ 0 := eQ ▸ (hs y).1
  obtain ⟨s1, s2, s3, s4⟩ := hS _ 64 β D L ne
  have same := hSame _ 64 (List.ofFn β) D L (Roots.rows Q) (by rw [eQ, rows_eq]) ne
  have wt : Weighted D M Q := fun i j h => ((hs y).2.1 j i h).2
  have cnt : (Roots.search 64 (List.ofFn β) D L).val.length ≤ B := by
    rw [← List.length_map (f := ofPath), ← List.toFinset_card_of_nodup s2, s3, eQ]
    exact (card_filter_le _ _).trans (card_roots_le (hs y).2)
  simp only [run, candidates, if_neg h1, candList, if_neg h0, val_bind, cost_bind, val_each, cost_each, val_pure,
    cost_pure, List.length_ofFn, ← hL, ← hQ, (horner_eq _ _).1, (horner_eq _ _).2, add_zero]
  refine ⟨?_, ?_⟩
  · show List.Forall₂ _ _ (List.map ofPath _)
    rw [← same, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun p hp => ⟨coords_eq _ n p ((s1 p hp).le.trans hD), rfl⟩
  · rw [← add_assoc]
    refine add_le_add (add_le_add (hCost _ N D m B M xs y).2 ((s4 B M len (eQ ▸ wt)).trans
      ((hP D Q (hs y).1).2.2.2 B M (natDegree_le_of_interpolates (hs y).2) wt).2)) ?_
    refine (List.sum_le_card_nsmul _ (N * (D + 1)) fun x hx => ?_).trans ?_
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      simp [s1 p hp]
    · rw [List.length_map, smul_eq_mul, mul_assoc]
      exact Nat.mul_le_mul_right _ cnt

theorem written_of : Written := by
  rintro mu l ⟨m, B, M⟩ gates f hp N D L bs run R
  obtain ⟨⟨f1, f2, f3, f4, f5, -⟩, hs⟩ := id hp
  have hxs : Function.Injective fun x : Fin N => cm x := rows_injective cm_injOn_rows f3
  have sol := Koetter.koetter_of Decoder.interp _ _ D m B M (fun x : Fin N => cm x) hs.2.1
  have hD : D < l.A - 1 := by
    by_contra h
    have h1 : (l.A - 1) ^ 2 ≤ N * D := by rw [pow_two]; exact Nat.mul_le_mul f5 (not_lt.1 h)
    exact absurd f4 (not_lt.2 h1)
  have deg : D + 1 ≤ 2 ^ (mu - l.k + 1) := by
    have := f2
    have : 0 < 2 ^ (mu - l.k) := by positivity
    simp only [D, degOf, pow_succ]
    omega
  have col := fun t => candidates_eq hRun hCost hS hSame hP rows_eq (xs := fun x : Fin N => cm x) deg hs.2.1
    fun r => f r t
  have hR : ∀ t < 2 ^ l.k, List.Forall₂ (Shows (fun x : Fin N => cm x) fun r => f r t) (R.getD t [])
      (columnList mu l (interp mu l (m, B, M)) f t) := fun t ht => by
    simp only [R, columnsOf, val_each]
    rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, List.getElem_range]
    exact (col t).1
  have hJ := fun t (ht : t ≤ 2 ^ l.k) => joined_keeps (fun x : Fin N => cm x) (l.A - 1) (fun t r => f r t) R
    (columnList mu l (interp mu l (m, B, M)) f) t fun i hi => hR i (by omega)
  have cl := fun t : ℕ => candList_ok (K := Fields.K) Fact.out sol fun r : Fin N => f r t
  have cs := fun t : ℕ => cands_ok hxs hD hs.1 sol fun r : Fin N => f r t
  have len : ∀ t ≤ 2 ^ l.k, (joined N (l.A - 1) R t).length ≤ L := fun t ht => by
    rw [(hJ t ht).length_eq, ← List.toFinset_card_of_nodup (joinList_nodup _ _ _
      (R := columnList mu l (interp mu l (m, B, M)) f) (fun t => (cl t).1) t),
      joinList_toFinset]
    refine (join_list _ N D l.A t _ _ _ hxs f4 f5 fun j _ => ?_).2
    exact (cl j).2 ▸ (cs j).1
  have tables : (joined N (l.A - 1) R (2 ^ l.k)).map (fun u => tableOf (mu - l.k) u.1) =
      (decodedList cm mu l (interp mu l (m, B, M)) f (2 ^ l.k)).map (tupleTable (mu - l.k) l.k) := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (hJ _ le_rfl).imp fun _ _ h => tableOf_eq h
  have val : run.val = (joined N (l.A - 1) R (2 ^ l.k)).map fun u => tableOf (mu - l.k) u.1 := by
    simp only [run, routine, val_bind, val_pure]
    rfl
  have cost : run.cost + 2 ^ l.k * (L * B * N) ≤ 2 ^ l.k * products N D (l.A - 1) m B M := by
    have c1 : (columnsOf bs cm mu l (m, B, M) f).cost ≤ 2 ^ l.k * (4 * (B + 1) * unknowns D B M * conditions N m +
        (D + 1) * B * (B + 1) ^ 2 * (M + 4097) + B * N * (D + 1)) := by
      rw [columnsOf, cost_each, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      exact (sum_le_card_nsmul _ _ _ fun t _ => (col t).2).trans (Nat.mul_le_mul_right _ (card_range _).le)
    have e : listBound N D (l.A - 1 + 1) = L := by rw [show l.A - 1 + 1 = l.A by omega]
    simp only [run, routine, cost_bind, cost_pure, add_zero]
    rw [products, e, mul_add (2 ^ l.k)]
    exact add_le_add c1 le_rfl
  refine ⟨fun ok => ?_, val ▸ (List.length_map _).trans_le (len _ le_rfl), fun W hW i hi => ?_, cost,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_self_add.trans cost)) hs.2.2, fun t ht => ⟨len t ht, ?_⟩⟩
  · rw [listDecode, if_pos hp, val, tables, List.find?_map, extGS]
    change _ = (Option.map _ (List.find? (fun P => decide (ok (tupleTable (mu - l.k) l.k P))) _)).getD 0
    cases List.find? _ _ <;> rfl
  · rw [val, tables] at hW
    obtain ⟨P, -, rfl⟩ := List.mem_map.1 hW
    refine dif_neg (not_lt.2 ((Nat.le_div_iff_mul_le (by positivity)).2 ?_))
    rwa [← pow_add, Nat.add_sub_cancel' f1]
  · rcases ht.lt_or_eq with h | rfl
    · rw [(hR t h).length_eq]
      exact (List.toFinset_card_of_nodup (cl t).1).symm.trans_le ((cl t).2 ▸ (cs t).2)
    · rw [List.getD_eq_default _ _ (by simp [R, columnsOf])]
      exact Nat.zero_le _

omit hRun hCost hS hSame hP rows_eq in
theorem written : Written :=
  written_of Interp.koetter_runs Interp.koetter_cost Roots.search_stmt Roots.same_stmt Roots.pinned_stmt Roots.ofRows_rows

end Aggregate.Decode
