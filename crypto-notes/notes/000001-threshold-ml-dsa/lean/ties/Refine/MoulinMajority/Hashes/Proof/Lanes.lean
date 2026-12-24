import Refine.MoulinMajority.Hashes.Statement.Calls
/-! # The layout of the long digest has no collision of its own -/
namespace Refine.MoulinMajority.Calls
open moulin_core
open Common (Bytes)

theorem flat_inj {α β : Type} (l : List α) (f g : α → List β) (hl : ∀ a ∈ l, (f a).length = (g a).length)
    (h : l.flatMap f = l.flatMap g) : ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (hl x (by simp))
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact ih (fun a ha => hl a (by simp [ha])) h2 a ha
theorem le_lead (s : Xof) : Rust.le 8 (s.lead 8) = (List.range 8).map s := by
  unfold Rust.le
  refine List.map_congr_left fun i hi => Fin.ext ?_
  have h0 := (s 0).isLt; have h1 := (s 1).isLt; have h2 := (s 2).isLt; have h3 := (s 3).isLt
  have h4 := (s 4).isLt; have h5 := (s 5).isLt; have h6 := (s 6).isLt; have h7 := (s 7).isLt
  have hi : i < 8 := List.mem_range.1 hi
  simp only [Xof.lead, Finset.sum_range_succ, Finset.sum_range_zero, Fin.ofNat]
  interval_cases i <;> norm_num <;> omega
theorem chunk_len (y : Bytes) (l : ℕ) (hl : l < 4) : ∀ r ∈ List.range (y.length / 544), ((y.drop (136 * (4 * r + l))).take 136).length = 136 := by
  intro r hr
  have := List.mem_range.1 hr
  simp only [List.length_take, List.length_drop]; omega
theorem lane_len (y : Bytes) (l : ℕ) (hl : l < 4) : (laneInput y (y.length / 544) l).length = 136 * (y.length / 544) := by
  unfold laneInput
  rw [List.length_flatMap, List.map_congr_left (chunk_len y l hl)]; simp [mul_comm]
/-- The two parts that the digest hashes: 64 bytes of SHAKE256 on each lane, word by word, and the rest of the string. -/
def partsOf (X : Ext) (y : Bytes) : List Bytes :=
  [(List.range 32).flatMap fun j => Rust.le 8 (wordOfFour (fun l => X.shake256 (laneInput y (y.length / 544) l)) j), y.drop (544 * (y.length / 544))]
theorem parts_short (X : Ext) (y : Bytes) : ∀ p ∈ partsOf X y, p.length < 2 ^ 61 := by
  have small : ∀ p ∈ partsOf X y, p.length < 544 := by
    simp only [partsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_drop]
    exact ⟨by simp [List.length_flatMap], by omega⟩
  exact fun p hp => (small p hp).trans (by decide)
/-- Two strings with the same parts are equal, or SHAKE256 collides in its first 64 bytes on one lane. -/
theorem parts_inj (X : Ext) (a b : Bytes) (h : partsOf X a = partsOf X b) :
    a = b ∨ ∃ l < 4, lane a l ≠ lane b l ∧ ∀ k < 64, X.shake256 (lane a l) k = X.shake256 (lane b l) k := by
  simp only [partsOf, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := h
  have w := flat_inj _ _ _ (fun j _ => by simp [Rust.le]) h1
  have agree (l : ℕ) (hl : l < 4) (k : ℕ) (hk : k < 64) :
      X.shake256 (laneInput a (a.length / 544) l) k = X.shake256 (laneInput b (b.length / 544) l) k := by
    have e := w (4 * (k / 8) + l) (List.mem_range.2 (by omega))
    simp only [wordOfFour, le_lead] at e
    have e2 := List.map_inj_left.1 e (k % 8) (List.mem_range.2 (by omega))
    simp only [Xof.past, show (4 * (k / 8) + l) % 4 = l by omega, show (4 * (k / 8) + l) / 4 = k / 8 by omega,
      show 8 * (k / 8) + k % 8 = k by omega] at e2
    exact e2
  by_cases c : ∀ l < 4, laneInput a (a.length / 544) l = laneInput b (b.length / 544) l
  · left
    have r : a.length / 544 = b.length / 544 := by
      have := congrArg List.length (c 0 (by decide))
      rw [lane_len _ _ (by decide), lane_len _ _ (by decide)] at this; omega
    refine List.ext_getElem? fun n => ?_
    by_cases hn : n < 544 * (a.length / 544)
    · have hl : n / 136 % 4 < 4 := Nat.mod_lt _ (by decide)
      have e := c _ hl
      unfold laneInput at e
      rw [← r] at e
      have f := flat_inj _ _ _ (fun q hq => by
        rw [chunk_len a _ hl q hq, chunk_len b _ hl q (r ▸ hq)]) e (n / 544) (List.mem_range.2 (by omega))
      have g := congrArg (·[n % 136]?) f
      simp only [List.getElem?_take, List.getElem?_drop, if_pos (Nat.mod_lt n (by decide : 0 < 136)),
        show 136 * (4 * (n / 544) + n / 136 % 4) + n % 136 = n by omega] at g
      exact g
    · rw [← r] at h2
      have g := congrArg (·[n - 544 * (a.length / 544)]?) h2
      simp only [List.getElem?_drop, show 544 * (a.length / 544) + (n - 544 * (a.length / 544)) = n by omega] at g
      exact g
  · right
    push Not at c
    obtain ⟨l, hl, ne⟩ := c
    exact ⟨l, hl, ne, agree l hl⟩
end Refine.MoulinMajority.Calls
