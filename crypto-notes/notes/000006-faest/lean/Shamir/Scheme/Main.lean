import Shamir.Scheme.Laws
/-! The statements of `Shamir/Spec/Polynomials.lean`. -/
namespace Faest.Shamir
open Rep3
open List (finRange)
variable {n : Nat}

theorem polynomialLaws : PolynomialLaws := fun _ _ _ a b hn hd => have := Small.ok a b; Small.laws hn hd

theorem shamirLaws : ShamirLaws := fun n a b => by
  have l : n.log2 < 6 := (Nat.log2_lt (by omega)).2 (by omega)
  have g : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  exact polynomialLaws _ _ _ (by omega) (by omega) Nat.lt_log2_self (by omega)

theorem exists_subset (A : Members n) {k} (h : k ≤ A.size) : ∃ Q : Members n, Q.size = k ∧ ∀ i, Q i → A i := by
  let l := ((finRange n).filter A).take k
  have nd : l.Nodup := ((List.nodup_finRange n).filter A).sublist (List.take_sublist ..)
  refine ⟨fun i => i ∈ l, ?_, fun i m => (List.mem_filter.1 (List.mem_of_mem_take (of_decide_eq_true m))).2⟩
  rw [Members.size, List.countP_eq_length_filter,
    ((List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) nd).2 fun i => by simp).length_eq, List.length_take,
    ← List.countP_eq_length_filter]
  exact Nat.min_eq_left h

theorem quorum_outside {d} (C : Members n) (h : C.size ≤ d) : ∃ Q : Members n, Q.size = n - d ∧ ∀ i, Q i → C i = false := by
  have := Small.size_outside C
  obtain ⟨Q, s, m⟩ := exists_subset (Small.outside C) (k := n - d) (by omega)
  exact ⟨Q, s, fun i q => by simpa using m i q⟩

theorem lawsDetect : LawsDetect := fun n S L => by
  have one (C : Members n) (x y) (c : C.size ≤ S.d) (vx : S.valid x) (vy : S.valid y) (e : ∀ i, C i = false → x i = y i) : x = y := by
    obtain ⟨Q, s, m⟩ := quorum_outside C c
    rw [← (L.sets Q s).recover x vx, ← (L.sets Q s).recover y vy]
    funext i p
    refine total_congr fun j _ => total_congr fun q _ => ?_
    cases h : Q j
    · simp [(L.sets Q s).recoverReads i p j q h, times]
    · rw [e j (m j h)]
  refine ⟨one, fun pos => ?_⟩
  let a : Fin n := ⟨0, by have := L.minority; omega⟩
  let C : Members n := (· = a)
  have c : C.size ≤ S.d := by
    have := (List.nodup_iff_count.1 (List.nodup_finRange n)) a
    rw [List.count_eq_countP] at this
    exact Nat.le_trans (Nat.le_of_eq (by unfold Members.size; congr 1)) (Nat.le_trans this pos)
  let y : Sharing n S.ν := fun i _ => if i = a then 1 else 0
  have off (i) (h : C i = false) : y i = fun _ => 0 := funext fun _ => ite_eq_right (by simpa [C] using h)
  have ne : y ≠ fun _ _ => 0 := fun e => by
    have := congrFun (congrFun e a) ⟨0, L.planes⟩
    simp only [y, ite_true] at this
    exact absurd this (by decide)
  refine ⟨fun e => ne (one C _ _ c ?_ ?_ off), fun e => ?_, fun e => ?_⟩
  · simp [Scheme.valid, e]
  · simp [Scheme.valid, e]
  · obtain ⟨Q, s, m⟩ := quorum_outside C c
    exact ne ((L.sets Q s).degree y (by simp [Scheme.lowDegree, e]) fun i q => off i (m i q))
  · obtain ⟨Q, s, m⟩ := quorum_outside C c
    exact ne ((L.sets Q s).codeword y (by simp [Scheme.codeword, e]) fun i q => off i (m i q))

theorem majorityNeeded : MajorityNeeded :=
  ⟨((polynomials 3 2 4).one fun i => i.val < 2).scale 1, ((polynomials 3 2 4).one fun i => i.val % 2 = 0).scale 1, by decide +kernel⟩

end Faest.Shamir
