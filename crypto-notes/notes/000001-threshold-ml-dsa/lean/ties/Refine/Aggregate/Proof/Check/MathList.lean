import Refine.Aggregate.Proof.Check.MathBits

open Finset

namespace Refine.Aggregate.Math.Check

def bitList (w x : ℕ) : List ℕ := (List.range w).filter x.testBit

def pop (w x : ℕ) : ℕ := (bitList w x).length

theorem mem_bitList {w x z : ℕ} : z ∈ bitList w x ↔ z < w ∧ x.testBit z = true := by
  simp [bitList]

theorem bitList_rising (w x : ℕ) : (bitList w x).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem pop_le (w x : ℕ) : pop w x ≤ w := by
  simpa [pop, bitList] using List.length_filter_le x.testBit (List.range w)

@[simp] theorem bitList_zero (w : ℕ) : bitList w 0 = [] := by simp [bitList]

theorem bitList_eq_nil {w x : ℕ} (hx : x < 2 ^ w) : bitList w x = [] ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  apply Nat.eq_of_testBit_eq
  intro z
  by_cases hz : z < w
  · have : z ∉ bitList w x := by simp [h]
    simpa [mem_bitList, hz] using this
  · simpa using Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem eq_of_rising {l m : List ℕ} (hl : l.Pairwise (· < ·)) (hm : m.Pairwise (· < ·))
    (h : ∀ x, x ∈ l ↔ x ∈ m) : l = m :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => absurd a (not_lt.2 b.le)) hl hm
    ((List.perm_ext_iff_of_nodup (hl.imp ne_of_lt) (hm.imp ne_of_lt)).2 h)

theorem sort_rising (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  (Finset.pairwise_sort s _).imp₂ (fun _ _ a b => lt_of_le_of_ne a b) (Finset.sort_nodup s _)

theorem sort_eq_of_rising {s : Finset ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·))
    (h : ∀ x, x ∈ s ↔ x ∈ l) : s.sort (· ≤ ·) = l :=
  eq_of_rising (sort_rising s) hl fun x => by simpa using h x

def Lowest (x t : ℕ) : Prop := x.testBit t = true ∧ ∀ z < t, x.testBit z = false

theorem testBit_pred : ∀ (t x : ℕ), Lowest x t → ∀ z, (x - 1).testBit z =
    if z < t then true else if z = t then false else x.testBit z
  | 0, x, h, z => by
    have h1 : x % 2 = 1 := by simpa [Nat.testBit_zero] using h.1
    cases z with
    | zero => simp [Nat.testBit_zero]; omega
    | succ z => simp [Nat.testBit_succ, show (x - 1) / 2 = x / 2 by omega]
  | t + 1, x, h, z => by
    have h0 : x % 2 = 0 := by
      have := h.2 0 (by omega)
      simp [Nat.testBit_zero] at this; omega
    have hx : x ≠ 0 := by rintro rfl; simpa using h.1
    have low : Lowest (x / 2) t := ⟨by simpa [Nat.testBit_succ] using h.1, fun z hz => by
      simpa [Nat.testBit_succ] using h.2 (z + 1) (by omega)⟩
    cases z with
    | zero => simp [Nat.testBit_zero]; omega
    | succ z =>
      rw [Nat.testBit_succ, show (x - 1) / 2 = x / 2 - 1 by omega, testBit_pred t _ low,
        Nat.testBit_succ]
      simp

theorem testBit_clear {x t : ℕ} (h : Lowest x t) (z : ℕ) :
    (x &&& (x - 1)).testBit z = (x.testBit z && decide (z ≠ t)) := by
  rw [Nat.testBit_and, testBit_pred t x h]
  split_ifs with a b
  · simp [h.2 z a]
  · simp [b]
  · simp [b]

theorem bitList_clear {w x t : ℕ} (h : Lowest x t) (ht : t < w) :
    bitList w x = t :: bitList w (x &&& (x - 1)) := by
  apply eq_of_rising (bitList_rising w x)
  · refine List.Pairwise.cons (fun z hz => ?_) (bitList_rising _ _)
    rw [mem_bitList, testBit_clear h] at hz
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with a | a
    · simp [h.2 z a] at hz
    · simp [a] at hz
  · intro z
    rw [List.mem_cons, mem_bitList, mem_bitList, testBit_clear h]
    by_cases a : z = t
    · simp [a, ht, h.1]
    · simp [a]

theorem clear_lt {x : ℕ} (hx : x ≠ 0) : x &&& (x - 1) < x :=
  lt_of_le_of_lt Nat.and_le_right (by omega)

def placesTo (w : ℕ) (xs : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).flatMap fun j => (bitList w (xs.getD j 0)).map (w * j + ·)

@[simp] theorem placesTo_zero (w : ℕ) (xs : List ℕ) : placesTo w xs 0 = [] := rfl

theorem placesTo_succ (w : ℕ) (xs : List ℕ) (m : ℕ) : placesTo w xs (m + 1) =
    placesTo w xs m ++ (bitList w (xs.getD m 0)).map (w * m + ·) := by
  simp [placesTo, List.range_succ, List.flatMap_append]

theorem mem_placesTo {w : ℕ} (hw : 0 < w) (xs : List ℕ) (m p : ℕ) :
    p ∈ placesTo w xs m ↔ p < w * m ∧ p ∈ bitSet w xs := by
  simp only [placesTo, List.mem_flatMap, List.mem_range, List.mem_map, mem_bitList]
  constructor
  · rintro ⟨j, hj, z, ⟨hz, hb⟩, rfl⟩
    refine ⟨?_, (mem_bitSet_add xs j hz).2 hb⟩
    calc w * j + z < w * (j + 1) := by rw [mul_add]; omega
      _ ≤ w * m := Nat.mul_le_mul_left _ hj
  · rintro ⟨hp, hb⟩
    refine ⟨p / w, (Nat.div_lt_iff_lt_mul hw).2 (by rwa [mul_comm]), p % w,
      ⟨Nat.mod_lt _ hw, (mem_bitSet hw xs p).1 hb⟩, Nat.div_add_mod p w⟩

theorem placesTo_rising {w : ℕ} (hw : 0 < w) (xs : List ℕ) (m : ℕ) :
    (placesTo w xs m).Pairwise (· < ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [placesTo_succ, List.pairwise_append]
    refine ⟨ih, (bitList_rising _ _).map _ (fun a b h => by omega), fun a ha b hb => ?_⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hb
    have := ((mem_placesTo hw xs m a).1 ha).1
    omega

theorem sort_bitSet {w : ℕ} (hw : 0 < w) (xs : List ℕ) :
    (bitSet w xs).sort (· ≤ ·) = placesTo w xs xs.length :=
  sort_eq_of_rising (placesTo_rising hw xs _) fun x => by
    rw [mem_placesTo hw]; exact ⟨fun h => ⟨lt_of_mem_bitSet h, h⟩, fun h => h.2⟩

def popTo (w : ℕ) (xs : List ℕ) (m : ℕ) : ℕ := ∑ j ∈ range m, pop w (xs.getD j 0)

@[simp] theorem popTo_zero (w : ℕ) (xs : List ℕ) : popTo w xs 0 = 0 := rfl

theorem popTo_succ (w : ℕ) (xs : List ℕ) (m : ℕ) :
    popTo w xs (m + 1) = popTo w xs m + pop w (xs.getD m 0) := sum_range_succ _ _

theorem popTo_le (w : ℕ) (xs : List ℕ) (m : ℕ) : popTo w xs m ≤ w * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [popTo_succ, mul_add]; have := pop_le w (xs.getD m 0); omega

theorem length_placesTo (w : ℕ) (xs : List ℕ) (m : ℕ) : (placesTo w xs m).length = popTo w xs m := by
  induction m with
  | zero => simp
  | succ m ih => simp [placesTo_succ, popTo_succ, ih, pop]

theorem card_bitSet {w : ℕ} (hw : 0 < w) (xs : List ℕ) :
    #(bitSet w xs) = popTo w xs xs.length := by
  rw [← length_placesTo, ← sort_bitSet hw, length_sort]

end Refine.Aggregate.Math.Check
