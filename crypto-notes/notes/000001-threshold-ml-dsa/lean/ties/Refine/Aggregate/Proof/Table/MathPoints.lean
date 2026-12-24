import Refine.Aggregate.Proof.Table.MathTerms

namespace Refine.Aggregate.Terms

variable {α β : Type}

def laneList (mu m b : ℕ) (p : List α) : List α :=
  let col := p.take mu
  let row := (p.drop mu).take m
  let rest := p.drop (mu + m)
  col.take 6 ++ col.drop (6 + b) ++ row.take 5 ++ row.drop (5 + b) ++ rest.take 2 ++
    (row.drop 5).take b ++ (col.drop 6).take b

theorem laneList_map (f : α → β) (mu m b : ℕ) (p : List α) :
    laneList mu m b (p.map f) = (laneList mu m b p).map f := by
  simp only [laneList, List.map_append, List.map_take, List.map_drop]

theorem laneList_length {mu m b : ℕ} {p : List α} (hc : 6 + b ≤ mu) (hr : 5 + b ≤ m)
    (hp : mu + m + 2 ≤ p.length) : (laneList mu m b p).length = mu - b + (m - b) + 2 + 2 * b := by
  simp only [laneList, List.length_append, List.length_take, List.length_drop]; omega

theorem laneList_get {mu m b k : ℕ} {p : List α} (hc : 6 + b ≤ mu) (hr : 5 + b ≤ m)
    (hp : mu + m + 2 ≤ p.length) (hk : k < mu - b + (m - b) + 2 + 2 * b) :
    (laneList mu m b p)[k]? = p[laneIx mu m b k]? := by
  simp only [laneList, laneIx, List.getElem?_append, List.length_append, List.length_take,
    List.length_drop, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

theorem pt_laneList [Zero α] {mu m b : ℕ} {p : List α} (hc : 6 + b ≤ mu) (hr : 5 + b ≤ m)
    (hp : mu + m + 2 ≤ p.length) :
    ∀ k < mu - b + (m - b) + 2 + 2 * b, pt (laneList mu m b p) k = lanePt mu m b (pt p) k := by
  intro k hk
  simp only [pt, lanePt, List.getD_eq_getElem?_getD, laneList_get hc hr hp hk]

def constAt (MU M cols k : ℕ) : Option ℕ :=
  if MU + M + 2 + 3 ≤ k then some 1
  else if (cols ≤ k ∧ k < MU) ∨ (MU + 18 ≤ k ∧ k < MU + M) then some 0 else none

def freeList (MU M cols : ℕ) (p : List α) : List α :=
  (p.zipIdx.filter fun x => (constAt MU M cols x.2).isNone).map Prod.fst

def freeBelow (MU M cols n : ℕ) : List ℕ :=
  (List.range n).filter fun k => (constAt MU M cols k).isNone

@[simp] theorem freeList_nil (MU M cols : ℕ) : freeList MU M cols ([] : List α) = [] := rfl

theorem freeList_concat (MU M cols : ℕ) (p : List α) (x : α) :
    freeList MU M cols (p ++ [x]) =
      freeList MU M cols p ++ if (constAt MU M cols p.length).isNone then [x] else [] := by
  simp only [freeList, List.zipIdx_append, List.filter_append, List.map_append]
  cases h : (constAt MU M cols p.length).isNone <;> simp [h]

theorem freeList_map (f : α → β) (MU M cols : ℕ) (p : List α) :
    freeList MU M cols (p.map f) = (freeList MU M cols p).map f := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p x ih =>
    rw [List.map_append, List.map_singleton, freeList_concat, freeList_concat, ih, List.length_map]
    split_ifs <;> simp

theorem freeBelow_succ (MU M cols n : ℕ) : freeBelow MU M cols (n + 1) =
    freeBelow MU M cols n ++ if (constAt MU M cols n).isNone then [n] else [] := by
  simp only [freeBelow, List.range_succ, List.filter_append]
  cases h : (constAt MU M cols n).isNone <;> simp [h]

theorem freeList_eq (MU M cols : ℕ) (p : List α) (d : α) :
    freeList MU M cols p = (freeBelow MU M cols p.length).map fun k => p.getD k d := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p x ih =>
    rw [freeList_concat, ih, List.length_append, List.length_singleton, freeBelow_succ,
      List.map_append]
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      have : k < p.length := List.mem_range.1 (List.mem_filter.1 hk).1
      simp [List.getElem?_append_left this]
    · split_ifs <;> simp

def freeCount (MU M cols n : ℕ) : ℕ :=
  min n cols + min (n - MU) 18 + min (n - (MU + M)) 5

theorem freeBelow_eq {MU M cols : ℕ} (hc : cols ≤ MU) (hm : 18 ≤ M) (n : ℕ) :
    freeBelow MU M cols n = (List.range (freeCount MU M cols n)).map (freeIx MU M cols) := by
  induction n with
  | zero => simp [freeBelow, freeCount]
  | succ n ih =>
    rw [freeBelow_succ, ih]
    by_cases h : (constAt MU M cols n).isNone
    · have h' : ¬ MU + M + 2 + 3 ≤ n ∧ ¬ ((cols ≤ n ∧ n < MU) ∨ (MU + 18 ≤ n ∧ n < MU + M)) := by
        unfold constAt at h; split_ifs at h <;> simp_all
      have e : freeCount MU M cols (n + 1) = freeCount MU M cols n + 1 := by
        unfold freeCount; omega
      have i : freeIx MU M cols (freeCount MU M cols n) = n := by
        unfold freeIx freeCount; split_ifs <;> omega
      rw [if_pos h, e, List.range_succ, List.map_append, List.map_singleton, i]
    · have h' : MU + M + 2 + 3 ≤ n ∨ ((cols ≤ n ∧ n < MU) ∨ (MU + 18 ≤ n ∧ n < MU + M)) := by
        unfold constAt at h; split_ifs at h <;> simp_all
      have e : freeCount MU M cols (n + 1) = freeCount MU M cols n := by
        unfold freeCount; omega
      rw [if_neg h, e, List.append_nil]

theorem freeCount_all {MU M cols : ℕ} (hc : cols ≤ MU) (hm : 18 ≤ M) :
    freeCount MU M cols (MU + M + 6) = cols + 23 := by unfold freeCount; omega

theorem freeList_length {MU M cols : ℕ} {p : List α} (hc : cols ≤ MU) (hm : 18 ≤ M)
    (hp : p.length = MU + M + 6) : (freeList MU M cols p).length = cols + 18 + 2 + 3 := by
  cases p with
  | nil => simp at hp
  | cons x q =>
    rw [freeList_eq _ _ _ _ x, List.length_map, freeBelow_eq hc hm, hp, freeCount_all hc hm]; simp

theorem pt_freeList [Zero α] {MU M cols : ℕ} {p : List α} (hc : cols ≤ MU) (hm : 18 ≤ M)
    (hp : p.length = MU + M + 6) :
    ∀ k < cols + 18 + 2 + 3, pt (freeList MU M cols p) k = freePt MU M cols (pt p) k := by
  intro k hk
  rw [freeList_eq _ _ _ _ 0, freeBelow_eq hc hm, hp, freeCount_all hc hm, List.map_map]
  simp only [pt, freePt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show k < cols + 23 by omega)]
  rfl

theorem pt_map [Zero α] [Zero β] (f : α → β) (h0 : f 0 = 0) (l : List α) :
    pt (l.map f) = fun k => f (pt l k) := by
  funext k
  simp only [pt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [h0]

end Refine.Aggregate.Terms
