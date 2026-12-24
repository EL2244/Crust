import Gyre.Records.Proof.Mimic
import Gyre.Reshare.Proof.Points
/-! # The seeded members of a dealer, and the polynomial through their streams -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Members)
open Gyre.Reshare (Committee)
variable {p : Setup} {c : Committee p} {M : Members p} {i l : Party p}

/-- The listed members, in the order of their points. -/
def ranked (c : Committee p) (M : Members p) : List (Party p) :=
  ((List.finRange p.N).filter fun l => (M l).isSome).mergeSort fun a b => (c.point a).val ≤ (c.point b).val
theorem seeded_eq (c : Committee p) (M : Members p) (i : Party p) :
    seeded c M i = ((ranked c M).rotate ((ranked c M).idxOf i + 1)).take (c.f + 1) := rfl
theorem ranked_nodup (c : Committee p) (M : Members p) : (ranked c M).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange _).filter _)
theorem mem_ranked : l ∈ ranked c M ↔ (M l).isSome := by simp [ranked]
theorem ranked_length (c : Committee p) (M : Members p) : (ranked c M).length = #{i | (M i).isSome} := by
  rw [← List.toFinset_card_of_nodup (ranked_nodup c M)]; congr 1; ext l; simp [mem_ranked]
theorem seeded_nodup (c : Committee p) (M : Members p) (i : Party p) : (seeded c M i).Nodup :=
  (List.take_sublist _ _).nodup (List.nodup_rotate.2 (ranked_nodup c M))
theorem seeded_listed (h : l ∈ seeded c M i) : (M l).isSome := mem_ranked.1 (List.mem_rotate.1 (List.mem_of_mem_take h))
theorem seeded_length_le (c : Committee p) (M : Members p) (i : Party p) : (seeded c M i).length ≤ c.f + 1 := List.length_take_le ..
theorem seeded_length (h : c.f + 1 ≤ #{i | (M i).isSome}) (i : Party p) : (seeded c M i).length = c.f + 1 := by
  rw [seeded_eq, List.length_take, List.length_rotate, ranked_length, min_eq_left h]
theorem seeded_card_le (c : Committee p) (M : Members p) (i : Party p) : #(seeded c M i).toFinset ≤ c.f + 1 :=
  (List.toFinset_card_le _).trans (seeded_length_le c M i)
theorem seeded_card (h : c.f + 1 ≤ #{i | (M i).isSome}) (i : Party p) : #(seeded c M i).toFinset = c.f + 1 := by
  rw [List.toFinset_card_of_nodup (seeded_nodup c M i), seeded_length h]
theorem seeded_congr {M' : Members p} (h : ∀ l, (M l).isSome = (M' l).isSome) (i : Party p) : seeded c M i = seeded c M' i := by
  simp only [seeded, h]
/-- A listed dealer comes last in the cyclic order that begins after it. -/
theorem rotate_last (hi : (M i).isSome) : ∃ A, (ranked c M).rotate ((ranked c M).idxOf i + 1) = A ++ [i] ∧ i ∉ A := by
  have hm : i ∈ ranked c M := mem_ranked.2 hi
  have lt := List.idxOf_lt_length_of_mem hm
  have e : (ranked c M).rotate ((ranked c M).idxOf i + 1) =
      ((ranked c M).drop ((ranked c M).idxOf i + 1) ++ (ranked c M).take ((ranked c M).idxOf i)) ++ [i] := by
    rw [List.rotate_eq_drop_append_take lt, List.take_succ_eq_append_getElem lt, List.getElem_idxOf, List.append_assoc]
  refine ⟨_, e, fun h => ?_⟩
  have nd := (List.nodup_rotate (n := (ranked c M).idxOf i + 1)).2 (ranked_nodup c M)
  rw [e] at nd
  exact (List.nodup_append.1 nd).2.2 i h i List.mem_cons_self rfl
/-- The dealer is not seeded when `f + 2` members are listed. -/
theorem not_mem_seeded (h : c.f + 2 ≤ #{i | (M i).isSome}) (i : Party p) : i ∉ seeded c M i := fun hi => by
  obtain ⟨A, e, hA⟩ := rotate_last (c := c) (seeded_listed hi)
  have len := congrArg List.length e
  rw [List.length_rotate, ranked_length, List.length_append, List.length_singleton] at len
  rw [seeded_eq, e, List.take_append_of_le_length (by omega)] at hi
  exact hA (List.mem_of_mem_take hi)
theorem anchor_seeded (h : 1 ≤ #{i | (M i).isSome}) (i : Party p) : anchor c M i ∈ seeded c M i := by
  have len : 0 < (seeded c M i).length := by
    rw [seeded_eq, List.length_take, List.length_rotate, ranked_length]; omega
  unfold anchor
  cases e : seeded c M i with
  | nil => rw [e] at len; cases len
  | cons a B => exact List.mem_cons_self
/-- With two listed members, the first one after `i` is listed and is not `i`. -/
theorem anchor_listed (h : 2 ≤ #{i | (M i).isSome}) (i : Party p) : (M (anchor c M i)).isSome ∧ anchor c M i ≠ i := by
  have hl := seeded_listed (anchor_seeded (c := c) (le_trans (by omega) h) i)
  refine ⟨hl, fun e => ?_⟩
  obtain ⟨A, e', hA⟩ := rotate_last (c := c) (e ▸ hl)
  have len := congrArg List.length e'
  rw [List.length_rotate, ranked_length, List.length_append, List.length_singleton] at len
  unfold anchor at e
  rw [seeded_eq, e'] at e
  cases A with
  | nil => simp at len; omega
  | cons a B => exact hA (by rw [← show a = i from e]; exact List.mem_cons_self)

/-- The points of the seeded members differ if all listed parties are members. -/
theorem seeded_inj (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (i : Party p) : Set.InjOn c.point (seeded c M i).toFinset :=
  ok.inj fun l hl => hM l (seeded_listed (List.mem_toFinset.1 hl))
theorem through_poly (c : Committee p) (M : Members p) (i : Party p) (s : Party p → Fq) :
    through c M i s = fun k : Fin (p.f + 1) => (Lagrange.interpolate (seeded c M i).toFinset c.point s).coeff k := by
  funext k; simp only [through, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor]
theorem natDegree_through (c : Committee p) (M : Members p) (i : Party p) (s : Party p → Fq) :
    (Lagrange.interpolate (seeded c M i).toFinset c.point s).natDegree ≤ c.f := by
  by_cases h0 : Lagrange.interpolate (seeded c M i).toFinset c.point s = 0
  · simp [h0]
  · refine Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h0).2 ?_)
    rw [Lagrange.interpolate_apply]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun l hl => ?_)
    refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((Polynomial.natDegree_C_mul_le _ _).trans_lt ?_))
    refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
    have := seeded_card_le c M i
    have := Finset.card_pos.2 ⟨l, hl⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun m _ => ?_).trans_lt (by rw [Finset.card_erase_of_mem hl, smul_eq_mul]; omega)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
/-- The polynomial has degree at most the bound of the committee. -/
theorem cut_through (c : Committee p) (M : Members p) (i : Party p) (s : Party p → Fq) : c.cut (through c M i s) = through c M i s := by
  funext k; unfold Committee.cut; split
  · rfl
  · rw [through_poly]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_through c M i s).trans_lt (by omega))).symm
theorem at_through (hf : c.f ≤ p.f) (M : Members p) (i : Party p) (s : Party p → Fq) (l : Party p) :
    c.at (through c M i s) l = (Lagrange.interpolate (seeded c M i).toFinset c.point s).eval (c.point l) := by
  rw [through_poly, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_through c M i s).trans hf)), Committee.at,
    Fin.sum_univ_eq_sum_range fun k => (Lagrange.interpolate (seeded c M i).toFinset c.point s).coeff k * c.point l ^ k]
/-- It takes the values of the seeded members. -/
theorem through_at (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (hl : l ∈ seeded c M i) (s : Party p → Fq) :
    c.at (through c M i s) l = s l := by
  rw [at_through ok.2.2.2.1, Lagrange.eval_interpolate_at_node s (seeded_inj ok hM i) (List.mem_toFinset.2 hl)]
/-- It is the only such polynomial within the bound. -/
theorem through_eq (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (hn : c.f + 1 ≤ #{i | (M i).isSome}) (i : Party p)
    {s : Party p → Fq} {P : Poly p} (hP : c.cut P = P) (h : ∀ l ∈ seeded c M i, c.at P l = s l) : through c M i s = P := by
  have := Lagrange.eq_interpolate_of_eval_eq (s := (seeded c M i).toFinset) (v := c.point) (r := s) (f := P.poly) (seeded_inj ok hM i)
    (Polynomial.degree_le_natDegree.trans_lt (by rw [seeded_card hn]; exact_mod_cast Nat.lt_succ_of_le (c.natDegree_of_cut hP)))
    fun l hl => (c.eval_poly P l).trans (h l (List.mem_toFinset.1 hl))
  rw [through_poly, ← this]
  funext k
  simp [Engine.Poly.poly, Polynomial.coeff_monomial, Fin.val_inj]
/-- Some polynomial within the bound takes given values at the seeded members. -/
theorem fits_seeded (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (i : Party p) (v : Party p → Fq) :
    ∃ P : Poly p, c.cut P = P ∧ ∀ l ∈ seeded c M i, c.at P l = v l :=
  ⟨through c M i v, cut_through .., fun _ hl => through_at ok hM hl v⟩
theorem through_zero (c : Committee p) (M : Members p) (i : Party p) : through c M i (fun _ => 0) = 0 := by
  funext k; simp [through]
theorem through_congr {s s' : Party p → Fq} (h : ∀ l ∈ seeded c M i, s l = s' l) : through c M i s = through c M i s' := by
  rw [through_poly, through_poly, Lagrange.interpolate_eq_of_values_eq_on _ _ fun l hl => h l (List.mem_toFinset.1 hl)]
end Gyre.Records
