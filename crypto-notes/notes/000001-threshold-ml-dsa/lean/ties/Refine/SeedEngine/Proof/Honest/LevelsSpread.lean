import Refine.SeedEngine.Statement.LevelsModel
import Refine.SeedEngine.Proof.Check.Levels
import Refine.SeedEngine.Proof.Plan.Fields
/-! # One layout for all levels -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open _root_.SeedEngine
open Finset hiding fold
variable {R : Type} [CommRing R] {C : Checks R}

/-- Each of n entries has a place of its own under N. -/
def Once (e : ℕ → ℕ) (n N : ℕ) : Prop := Set.InjOn e (Set.Iio n) ∧ ∀ i < n, e i < N
theorem spread_at {e : ℕ → ℕ} {l : List R} (h : Set.InjOn e (Set.Iio l.length)) {i : ℕ} (hi : i < l.length) :
    spread e l (e i) = l.getD i 0 := by
  refine sum_eq_single_of_mem i (by simp [hi]) fun k hk ne => absurd (h ?_ hi (mem_filter.1 hk).2) ne
  exact mem_range.1 (mem_filter.1 hk).1
theorem inner_spread {e : ℕ → ℕ} {a b : List R} {N : ℕ} (h : Once e a.length N) (hl : b.length = a.length) :
    SeedEngine.inner N (spread e a) (spread e b) = dot a b := by
  rw [dot_getD a b (n := a.length) (by omega), SeedEngine.inner,
    ← sum_fiberwise_of_maps_to (s := range a.length) (t := range N) (g := e) fun i hi => mem_range.2 (h.2 i (mem_range.1 hi))]
  refine sum_congr rfl fun k _ => ?_
  rw [spread, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h1, rfl⟩ := mem_filter.1 hi
  rw [spread_at (hl ▸ h.1) (hl ▸ mem_range.1 h1)]

/-- The block of entry i and its place in the block, for n entries in the first part. -/
def blk (n s s' i : ℕ) : ℕ := if i < n then i / s else (i - n) / s'
def off (n s s' i : ℕ) : ℕ := if i < n then i % s else s + (i - n) % s'
section Block
variable {n w s s' b i : ℕ} (h1 : n ≤ b * s) (h2 : w ≤ b * s')
include h1 h2
theorem blk_off (hi : i < n + w) : blk n s s' i < b ∧ off n s s' i < s + s' ∧ (i < n ↔ off n s s' i < s) := by
  unfold blk off
  split
  · next c =>
    have : 0 < s := Nat.pos_of_ne_zero fun e => by simp [e] at h1; omega
    have := Nat.mod_lt i this
    exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), by omega, by omega⟩
  · next c =>
    have : 0 < s' := Nat.pos_of_ne_zero fun e => by simp [e] at h2; omega
    have := Nat.mod_lt (i - n) this
    exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), by omega, by omega⟩
theorem blk_back (hi : i < n + w) : i = if off n s s' i < s then blk n s s' i * s + off n s s' i
    else n + (blk n s s' i * s' + (off n s s' i - s)) := by
  have := (blk_off h1 h2 hi).2.2
  by_cases c : i < n
  · rw [if_pos (this.1 c)]; simp only [blk, off, if_pos c]; exact (Nat.div_add_mod' i s).symm
  · rw [if_neg fun k => c (this.2 k)]; simp only [blk, off, if_neg c, Nat.add_sub_cancel_left, Nat.div_add_mod']; omega
end Block
theorem block_sum {a c : List R} {s s' b m k : ℕ} (h1 : a.length ≤ b * s) (h2 : c.length ≤ b * s') (hk : k < s + s') :
    ∑ i ∈ range (a ++ c).length with blk a.length s s' i = m ∧ off a.length s s' i = k, (a ++ c).getD i 0 =
      lay s s' a c (m * (s + s') + k) := by
  have back : ∀ i ∈ (range (a ++ c).length).filter fun i => blk a.length s s' i = m ∧ off a.length s s' i = k,
      (i < a.length ↔ k < s) ∧ i = if k < s then m * s + k else a.length + (m * s' + (k - s)) := fun i hi => by
    obtain ⟨h, rfl, rfl⟩ := mem_filter.1 hi
    have h : i < a.length + c.length := by simpa using h
    exact ⟨(blk_off h1 h2 h).2.2, blk_back h1 h2 h⟩
  rw [lay_block _ _ _ hk]
  split
  · next d =>
    rw [sum_congr rfl fun i hi => List.getD_append a c 0 i ((back i hi).1.2 d)]
    refine sum_eq_single _ (fun i hi ne => absurd (by simpa [d] using (back i hi).2) ne) fun h => ?_
    refine List.getD_eq_default _ _ (not_lt.1 fun l => h (mem_filter.2 ⟨by simp; omega, ?_, ?_⟩))
    · rw [blk, if_pos l, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt d, Nat.add_zero]
    · rw [off, if_pos l, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d]
  · next d =>
    rw [sum_congr rfl fun i hi => List.getD_append_right a c 0 i (not_lt.1 fun l => d ((back i hi).1.1 l))]
    rw [sum_eq_single (a.length + (m * s' + (k - s))) (fun i hi ne => absurd (by simpa [d] using (back i hi).2) ne) fun h => ?_,
      Nat.add_sub_cancel_left]
    rw [Nat.add_sub_cancel_left]
    refine List.getD_eq_default _ _ (not_lt.1 fun l => h (mem_filter.2 ⟨by simp; omega, ?_, ?_⟩))
    · rw [blk, if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    · rw [off, if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega

/-- The layout before a level, from the layout e after it. -/
def before (n s s' B : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ := blk n s s' i * B + e (off n s s' i)
theorem split_eq {B m k m' k' : ℕ} (h : k < B) (h' : k' < B) : m * B + k = m' * B + k' ↔ m = m' ∧ k = k' := by
  refine ⟨fun e => ?_, fun e => by rw [e.1, e.2]⟩
  have e1 := congrArg (· / B) e
  have e2 := congrArg (· % B) e
  simp only [Nat.mul_comm _ B, Nat.mul_add_div (show B > 0 by omega), Nat.div_eq_of_lt h, Nat.div_eq_of_lt h', Nat.mul_add_mod,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at e1 e2
  exact ⟨e1, e2⟩
theorem once_before {n w s s' b B : ℕ} {e : ℕ → ℕ} (h1 : n ≤ b * s) (h2 : w ≤ b * s') (h : Once e (s + s') B) :
    Once (before n s s' B e) (n + w) (b * B) := by
  refine ⟨fun i hi j hj e' => ?_, fun i hi => ?_⟩
  · have a := blk_off h1 h2 hi
    have a' := blk_off h1 h2 hj
    obtain ⟨e1, e2⟩ := (split_eq (h.2 _ a.2.1) (h.2 _ a'.2.1)).1 e'
    have e3 := h.1 a.2.1 a'.2.1 e2
    rw [blk_back h1 h2 hi, e1, e3, ← blk_back h1 h2 hj]
  · have a := blk_off h1 h2 hi
    have := h.2 _ a.2.1
    have : (blk n s s' i + 1) * B ≤ b * B := Nat.mul_le_mul_right _ a.1
    rw [Nat.add_mul] at this
    unfold before; omega
theorem spread_before {a c : List R} {s s' b B m k : ℕ} {e : ℕ → ℕ} (h1 : a.length ≤ b * s) (h2 : c.length ≤ b * s') (h : Once e (s + s') B)
    (hk : k < B) : spread (before a.length s s' B e) (a ++ c) (m * B + k) =
      ∑ j ∈ range (s + s') with e j = k, lay s s' a c (m * (s + s') + j) := by
  have lt : ∀ i ∈ range (a ++ c).length, off a.length s s' i < s + s' := fun i hi => (blk_off h1 h2 (by simpa using hi)).2.1
  rw [spread, ← sum_fiberwise_of_maps_to (g := off a.length s s') (t := (range (s + s')).filter fun j => e j = k)]
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨j1, j2⟩ := mem_filter.1 hj
    rw [← block_sum h1 h2 (mem_range.1 j1), filter_filter]
    refine sum_congr (filter_congr fun i hi => ?_) fun _ _ => rfl
    rw [before, split_eq (h.2 _ (lt i hi)) hk]
    exact ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, by rw [x.2, j2]⟩, x.2⟩⟩
  · intro i hi
    obtain ⟨i1, i2⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨mem_range.2 (lt i i1), ((split_eq (h.2 _ (lt i i1)) hk).1 i2).2⟩
/-- A fold of the spread entries is the spread of the folded blocks. -/
theorem fold_before {a c : List R} {s s' b B k : ℕ} {e : ℕ → ℕ} {X : ℕ → R} (z : R) (h1 : a.length ≤ b * s) (h2 : c.length ≤ b * s')
    (h : Once e (s + s') B) (hX : ∀ k < b * B, X k = spread (before a.length s s' B e) (a ++ c) k) (hk : k < B) :
    fold C.nodes b B X z k = spread e (blend (basisAt C b z) s a ++ blend (basisAt C b z) s' c) k := by
  rw [← map_all, ← List.range_eq_range', spread, List.length_map, List.length_range,
    sum_congr rfl fun j hj => (getD_range_map _ _ j).trans (if_pos (mem_range.1 (mem_filter.1 hj).1))]
  simp only [fold]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have : (m + 1) * B ≤ b * B := Nat.mul_le_mul_right _ (mem_range.1 hm)
  rw [Nat.add_mul] at this
  rw [hX _ (by omega), spread_before h1 h2 h hk, mul_sum]

end Refine.SeedEngine.Batch.Check.Proof
