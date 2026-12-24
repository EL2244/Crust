import Rime.Proof.Lemmas.Sampler.SFixStmt

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Fix
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

section Fold
variable {α : Type*}

theorem foldl_snoc_append (f : List α → ℕ → α) (l : List ℕ) (init : List α) :
    ∃ t : List α, l.foldl (fun d n => d ++ [f d n]) init = init ++ t ∧ t.length = l.length := by
  induction l generalizing init with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons n l ih =>
    obtain ⟨t, ht, hl⟩ := ih (init ++ [f init n])
    refine ⟨f init n :: t, ?_, by simp [hl]⟩
    rw [List.foldl_cons, ht]; simp

theorem foldl_snoc_length (f : List α → ℕ → α) (l : List ℕ) (init : List α) :
    (l.foldl (fun d n => d ++ [f d n]) init).length = init.length + l.length := by
  obtain ⟨t, ht, hl⟩ := foldl_snoc_append f l init
  rw [ht, List.length_append, hl]

theorem foldl_snoc_getD_lt (f : List α → ℕ → α) (l : List ℕ) (init : List α) (k : ℕ) (x : α)
    (hk : k < init.length) : (l.foldl (fun d n => d ++ [f d n]) init).getD k x = init.getD k x := by
  obtain ⟨t, ht, _⟩ := foldl_snoc_append f l init
  rw [ht, List.getD_append _ _ _ _ hk]

theorem foldl_snoc_rec (f : List α → ℕ → α) (x : α)
    (hloc : ∀ (d d' : List α) (n : ℕ), (∀ k < n, d.getD k x = d'.getD k x) → f d n = f d' n)
    (init : List α) (a c i : ℕ) (ha : init.length = a) (hi : i < c) :
    ((List.range' a c).foldl (fun d n => d ++ [f d n]) init).getD (a + i) x =
      f ((List.range' a c).foldl (fun d n => d ++ [f d n]) init) (a + i) := by
  set G : List α → ℕ → List α := fun d n => d ++ [f d n] with hG
  set P := (List.range' a i).foldl G init with hP
  have hPl : P.length = a + i := by rw [hP, foldl_snoc_length, List.length_range', ha]
  have hsplit : List.range' a c = List.range' a i ++ ((a + i) :: List.range' (a + i + 1) (c - i - 1)) := by
    rw [← List.range'_succ, List.range'_append_1]
    congr 1; omega
  have hfull : (List.range' a c).foldl G init =
      (List.range' (a + i + 1) (c - i - 1)).foldl G (P ++ [f P (a + i)]) := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hlen1 : a + i < (P ++ [f P (a + i)]).length := by simp [hPl]
  have hent : ((List.range' a c).foldl G init).getD (a + i) x = f P (a + i) := by
    rw [hfull, foldl_snoc_getD_lt f _ _ _ _ hlen1, List.getD_append_right _ _ _ _ (by omega)]
    simp [hPl]
  rw [hent]
  apply hloc
  intro k hk
  have h1 := foldl_snoc_getD_lt f (List.range' (a + i + 1) (c - i - 1)) (P ++ [f P (a + i)]) k x
    (by simp [hPl]; omega)
  rw [hfull, h1, List.getD_append _ _ _ _ (by omega)]

end Fold

def fL (m : List ℕ) (d : List ℤ) (n : ℕ) : ℤ :=
  Int.fdiv (((List.range' 2 (n - 1)).map fun (r : ℕ) => (r : ℤ) * mulF (cCoef m r) (d.getD (n - r) 0)).sum) (n : ℤ)

def fQ (m : List ℕ) (d : List ℚ) (n : ℕ) : ℚ :=
  ((List.range' 2 (n - 1)).map fun (r : ℕ) => (r : ℚ) * (cQ m r * d.getD (n - r) 0)).sum / (n : ℚ)

theorem dList_eq (m : List ℕ) : dList m = (List.range' 2 9).foldl (fun d n => d ++ [fL m d n]) [one, 0] := rfl

theorem dQ_eq (m : List ℕ) : dQ m = (List.range' 2 9).foldl (fun d n => d ++ [fQ m d n]) [1, 0] := rfl

theorem fL_loc (m : List ℕ) (d d' : List ℤ) (n : ℕ) (h : ∀ k < n, d.getD k 0 = d'.getD k 0) :
    fL m d n = fL m d' n := by
  unfold fL
  congr 2
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range'_1] at hr
  rw [h (n - r) (by omega)]

theorem fQ_loc (m : List ℕ) (d d' : List ℚ) (n : ℕ) (h : ∀ k < n, d.getD k 0 = d'.getD k 0) :
    fQ m d n = fQ m d' n := by
  unfold fQ
  congr 2
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range'_1] at hr
  rw [h (n - r) (by omega)]

theorem dList_rec (m : List ℕ) (n : ℕ) (h2 : 2 ≤ n) (h10 : n ≤ 10) :
    (dList m).getD n 0 = fL m (dList m) n := by
  have := foldl_snoc_rec (fL m) 0 (fL_loc m) [one, 0] 2 9 (n - 2) rfl (by omega)
  rw [show 2 + (n - 2) = n by omega] at this
  rw [dList_eq]; exact this

theorem dQ_rec (m : List ℕ) (n : ℕ) (h2 : 2 ≤ n) (h10 : n ≤ 10) :
    (dQ m).getD n 0 = fQ m (dQ m) n := by
  have := foldl_snoc_rec (fQ m) 0 (fQ_loc m) [1, 0] 2 9 (n - 2) rfl (by omega)
  rw [show 2 + (n - 2) = n by omega] at this
  rw [dQ_eq]; exact this

theorem dHead : DHead := by
  intro m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dList_eq, foldl_snoc_getD_lt _ _ _ _ _ (by simp)]; rfl
  · rw [dList_eq, foldl_snoc_getD_lt _ _ _ _ _ (by simp)]; rfl
  · unfold dR; rw [dQ_eq, foldl_snoc_getD_lt _ _ _ _ _ (by simp)]; simp
  · unfold dR; rw [dQ_eq, foldl_snoc_getD_lt _ _ _ _ _ (by simp)]; simp

end Rime.Lemmas.Sampler.S.Fix
