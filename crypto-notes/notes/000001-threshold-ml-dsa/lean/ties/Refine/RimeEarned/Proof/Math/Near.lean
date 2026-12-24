import Refine.RimeEarned.Proof.Math.Pick
/-! # The places that may move -/
noncomputable section
namespace Refine.RimeEarned.Picks
open Classical Finset
/-- In an increasing list, the first entry of largest value is the least one. -/
theorem argmax_least {L : List ℕ} (hL : L.Pairwise (· < ·)) {f : ℕ → ℤ} {m : ℕ} (hm : m ∈ L) (h1 : ∀ a ∈ L, f a ≤ f m)
    (h2 : ∀ a ∈ L, a < m → f a < f m) : L.argmax f = some m := by
  refine List.argmax_eq_some_iff.2 ⟨hm, h1, fun a ha e => ?_⟩
  by_contra c
  have la := List.idxOf_lt_length_of_mem ha
  have lm := List.idxOf_lt_length_of_mem hm
  have := List.pairwise_iff_getElem.1 hL _ _ la lm (by omega)
  rw [List.getElem_idxOf, List.getElem_idxOf] at this
  exact absurd (h2 a ha this) (not_lt.2 e)
/-- The first k places of line 3. -/
def nearTo (x : ℕ → ℤ) (I : List ℕ) (k : ℕ) : List ℕ :=
  (fun l => l ++ ((I.filter (· ∉ l)).argmax fun p => |2 * x p - 1|).toList)^[k] []
theorem near_eq (x : ℕ → ℤ) (I : List ℕ) : Group.near x I = nearTo x I 16 := rfl
/-- The key of entry j while the places l are taken. -/
def key (x : ℕ → ℤ) (I l : List ℕ) (j : ℕ) : ℕ := if I[j]! ∈ l then 0 else (2 * x I[j]! - 1).natAbs
theorem nearTo_succ {x : ℕ → ℤ} {I : List ℕ} (hI : I.Pairwise (· < ·)) {k r : ℕ} (hk : (nearTo x I k).length < I.length)
    (hr : r < I.length) (h1 : ∀ j < I.length, key x I (nearTo x I k) j ≤ key x I (nearTo x I k) r)
    (h2 : ∀ j < r, key x I (nearTo x I k) j < key x I (nearTo x I k) r) :
    I[r]! ∉ nearTo x I k ∧ nearTo x I (k + 1) = nearTo x I k ++ [I[r]!] := by
  have e : nearTo x I (k + 1) = nearTo x I k ++ ((I.filter (· ∉ nearTo x I k)).argmax fun p => |2 * x p - 1|).toList :=
    Function.iterate_succ_apply' _ _ _
  rw [e]
  generalize nearTo x I k = l at *
  have nd : I.Nodup := hI.imp ne_of_lt
  have hn : I[r]! ∉ l := fun c => by
    refine absurd (List.subperm_of_subset nd fun p hp => ?_).length_le (not_le.2 hk)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have := h1 j hj
    unfold key at this
    rw [if_pos c, getElem!_pos I j hj] at this
    by_contra d
    rw [if_neg d] at this
    omega
  have kr : (key x I l r : ℤ) = |2 * x I[r]! - 1| := by rw [key, if_neg hn, Int.natCast_natAbs]
  have kj : ∀ j (hj : j < I.length), I[j] ∉ l → (key x I l j : ℤ) = |2 * x I[j] - 1| := fun j hj c => by
    rw [key, getElem!_pos I j hj, if_neg c, Int.natCast_natAbs]
  refine ⟨hn, ?_⟩
  rw [argmax_least (m := I[r]!) (hI.filter _)]
  · rfl
  · exact List.mem_filter.2 ⟨by rw [getElem!_pos I r hr]; exact List.getElem_mem hr, by simpa using hn⟩
  · intro a ha
    obtain ⟨ha, c⟩ := List.mem_filter.1 ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [← kr, ← kj j hj (by simpa using c)]
    exact_mod_cast h1 j hj
  · intro a ha lt
    obtain ⟨ha, c⟩ := List.mem_filter.1 ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [← kr, ← kj j hj (by simpa using c)]
    rw [getElem!_pos I r hr] at lt
    have : j < r := by
      by_contra d
      rcases Nat.eq_or_lt_of_le (not_lt.1 d) with rfl | d
      · omega
      · have := List.pairwise_iff_getElem.1 hI _ _ hr hj d; omega
    exact_mod_cast h2 j this
theorem key_concat {x : ℕ → ℤ} {I : List ℕ} (hI : I.Nodup) (l : List ℕ) {r j : ℕ} (hr : r < I.length) (hj : j < I.length) :
    key x I (l ++ [I[r]!]) j = if j = r then 0 else key x I l j := by
  unfold key
  by_cases c : j = r
  · rw [if_pos c, if_pos (by simp [c])]
  · have : I[j]! ≠ I[r]! := by
      rw [getElem!_pos I r hr, getElem!_pos I j hj]
      exact fun e => c (hI.getElem_inj_iff.1 e)
    simp only [if_neg c, List.mem_append, List.mem_singleton, this, or_false]

/-- The move of place p after the first k bits of n. -/
def moveTo (x : ℕ → ℤ) (N : List ℕ) (n k p : ℕ) : ℤ := if ∃ i < k, n.testBit i ∧ N[i]! = p then (if 0 < x p then 1 else -1) else 0
theorem moveTo_all (x : ℕ → ℤ) (N : List ℕ) (n p : ℕ) : moveTo x N n 16 p = move x N n p := by
  unfold moveTo move; congr
theorem moveTo_zero (x : ℕ → ℤ) (N : List ℕ) (n p : ℕ) : moveTo x N n 0 p = 0 := by simp [moveTo]
theorem moveTo_skip (x : ℕ → ℤ) {N : List ℕ} {n k p : ℕ} (h : ¬ (n.testBit k ∧ N[k]! = p)) : moveTo x N n (k + 1) p = moveTo x N n k p := by
  simp only [moveTo, Nat.exists_lt_succ_right, h, or_false]
theorem moveTo_take (x : ℕ → ℤ) {N : List ℕ} (hN : N.Nodup) {n k : ℕ} (hk : k < N.length) (h : n.testBit k) :
    moveTo x N n k N[k]! = 0 ∧ moveTo x N n (k + 1) N[k]! = if 0 < x N[k]! then 1 else -1 := by
  refine ⟨if_neg fun ⟨i, hi, _, e⟩ => ?_, if_pos ⟨k, by omega, h, rfl⟩⟩
  rw [getElem!_pos N k hk, getElem!_pos N i (by omega)] at e
  have := hN.getElem_inj_iff.1 e
  omega
end Refine.RimeEarned.Picks
