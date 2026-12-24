import Gyre.Async.Proof.Signing.LuckTail
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Whole.Chain
variable {L : Type} [Field L] [Algebra Fq L]

section Lists
variable (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L))))
variable (st : Step) (dg : Option (Digest ℕ (V L))) (ts : List (V L))
abbrev rK (v : List (V L)) : Place (V L) := .check s st i false ⟨dg, [], ts, v⟩
abbrev lK (v : List (V L)) : Place (V L) := .check s st i true ⟨dg, [], ts, v⟩
def upto (pre : Place (V L) → List (Place (V L))) (y : Place (V L)) : List (Place (V L)) := pre y ++ [y]
theorem upto_topD (v : List (V L)) : upto preD (topD (s, i, prev, N, ro, v)) =
    zD s i prev N ro :: oD s i prev N ro :: if v.length ≤ 56 then tail (rD s i prev N ro) (lD s i prev N ro) v else [] := by
  by_cases h : v.length ≤ 56
  · simp [upto, preD, topD, tail, h, List.take_of_length_le (show v.length ≤ 58 by omega), show v.length ≤ 58 by omega]
  · simp [upto, preD, topD, h]
theorem upto_topK (v : List (V L)) : upto preK (topK (s, st, i, dg, ts, v)) = tail (rK s i st dg ts) (lK s i st dg ts) v := by
  by_cases h : v.length ≤ 58
  · simp [upto, preK, topK, tail, h, List.take_of_length_le h]
  · simp [upto, preK, topK, tail, h]
end Lists
theorem isD_topD (z : DT L) : isD (topD z) := by
  obtain ⟨s, i, prev, N, ro, v⟩ := z
  by_cases h : v.length ≤ 56 <;> simp [topD, isD, h]
theorem isK_topK (z : KT L) : isK (topK z) := by
  obtain ⟨s, st, j, dg, ts, v⟩ := z
  by_cases h : v.length ≤ 58 <;> simp [topK, isK, h]

structure Ordered (cls : Place (V L) → Prop) (pre : Place (V L) → List (Place (V L))) (w : ℕ) : Prop where
  len : ∀ y, cls y → (upto pre y).length ≤ w
  calls : ∀ y, cls y → ∀ z ∈ upto pre y, cls z
  before : ∀ y, cls y → ∀ j z, (upto pre y)[j]? = some z → ∀ u ∈ pre z, u ∈ (upto pre y).take j
theorem rnds_take (rp : List (V L) → Place (V L)) (v : List (V L)) {b : ℕ} (hb : b < (v.length - 1) / 2) :
    rnds rp (v.take (2 * b + 2)) = (rnds rp v).take b := by
  unfold rnds
  rw [← List.map_take, List.take_range, min_eq_left hb.le, List.length_take, min_eq_left (by omega),
    show (2 * b + 2 - 1) / 2 = b by omega]
  exact List.map_congr_left fun a ha => by
    rw [List.take_take, min_eq_left (by have := List.mem_range.1 ha; omega)]
theorem mem_rnds {rp : List (V L) → Place (V L)} {v : List (V L)} {z} (h : z ∈ rnds rp v) :
    ∃ w, z = rp w ∧ w.length ≤ v.length := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 h
  exact ⟨_, rfl, List.length_take_le' ..⟩
theorem get_last {α : Type} {l : List α} {y z : α} {j : ℕ} (h : (l ++ [y])[j]? = some z) :
    (j < l.length ∧ l[j]? = some z) ∨ (j = l.length ∧ z = y) := by
  by_cases hj : j < l.length
  · exact .inl ⟨hj, by rwa [List.getElem?_append_left hj] at h⟩
  · have := (List.getElem?_eq_some_iff.1 h).1
    simp only [List.length_append, List.length_singleton] at this
    obtain rfl : j = l.length := by omega
    exact .inr ⟨rfl, by simpa using h.symm⟩
theorem orderedG : Ordered (L := L) isG (fun _ => []) 1 :=
  ⟨fun _ _ => le_rfl, fun y hy z hz => by obtain rfl : z = y := by simpa [upto] using hz
                                          exact hy, fun _ _ _ _ _ _ h => nomatch h⟩
theorem orderedK : Ordered (L := L) isK preK 29 where
  len y hy := by
    cases y <;> try exact hy.elim
    have := hy.2
    simp only [upto, preK, List.length_append, rnds_length, List.length_singleton]
    omega
  calls y hy z hz := by
    cases y <;> try exact hy.elim
    rcases List.mem_append.1 hz with hz | hz
    · simp only [preK] at hz
      obtain ⟨w, rfl, hw⟩ := mem_rnds hz
      exact ⟨rfl, hw.trans hy.2⟩
    · obtain rfl := List.mem_singleton.1 hz
      exact hy
  before y hy j z hz u hu := by
    cases y <;> try exact hy.elim
    rcases get_last hz with ⟨hj, h⟩ | ⟨rfl, rfl⟩
    · rw [upto, List.take_append_of_le_length hj.le]
      simp only [preK, rnds_length] at hj h hu ⊢
      rw [rnds_get _ _ hj] at h
      obtain rfl := Option.some.inj h
      rwa [← rnds_take _ _ hj]
    · rwa [upto, List.take_left]
theorem orderedD : Ordered (L := L) isD preD 30 where
  len y hy := by
    cases y <;> try exact hy.elim
    rename_i s i n h
    have := hy.2
    simp only [upto, preD, List.length_append, List.length_singleton]
    split_ifs
    · simp
    · simp
    · rw [List.length_cons, List.length_cons, rnds_length]
      omega
  calls y hy z hz := by
    cases y <;> try exact hy.elim
    rename_i s i n h
    rcases List.mem_append.1 hz with hz | hz
    · simp only [preD] at hz
      split_ifs at hz
      · cases hz
      · obtain rfl := List.mem_singleton.1 hz
        exact ⟨rfl, Nat.zero_le _⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨rfl, Nat.zero_le _⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨rfl, Nat.zero_le _⟩
      · obtain ⟨w, rfl, hw⟩ := mem_rnds hz
        exact ⟨rfl, hw.trans hy.2⟩
    · obtain rfl := List.mem_singleton.1 hz
      exact hy
  before y hy j z hz u hu := by
    cases y <;> try exact hy.elim
    rename_i s i n h
    rcases get_last hz with ⟨hj, h1⟩ | ⟨rfl, rfl⟩
    · rw [upto, List.take_append_of_le_length hj.le]
      simp only [preD] at hj h1 ⊢
      split_ifs at hj h1 ⊢ with h0 h3
      · cases hj
      · obtain rfl : j = 0 := by simpa using hj
        obtain rfl := Option.some.inj h1
        simp [preD] at hu
      cases j with
      | zero =>
        obtain rfl := Option.some.inj h1
        simp [preD] at hu
      | succ j =>
        cases j with
        | zero =>
          obtain rfl := Option.some.inj h1
          simp only [preD, if_neg (show (3 : ℕ) ≠ 0 by omega), if_true, List.mem_singleton] at hu
          subst hu
          simp
        | succ j =>
          rw [List.length_cons, List.length_cons, rnds_length, Nat.add_lt_add_iff_right, Nat.add_lt_add_iff_right] at hj
          rw [List.getElem?_cons_succ, List.getElem?_cons_succ, rnds_get _ _ hj] at h1
          obtain rfl := Option.some.inj h1
          rw [List.take_succ_cons, List.take_succ_cons, ← rnds_take _ _ hj]
          simpa [preD] using hu
    · rwa [upto, List.take_left]

end Gyre.Async.Base.Luck
