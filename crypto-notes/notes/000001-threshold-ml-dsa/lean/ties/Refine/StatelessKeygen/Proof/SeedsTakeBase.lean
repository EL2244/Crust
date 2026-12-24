import Refine.StatelessKeygen.Proof.Base
import Refine.Stateless.Proof.Wipes
/-! # Facts on lists of parties, needed bytes and blocks -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)
namespace Take

theorem from_slice_val' {N : Usize} (a : Std.Array U8 N) (s : Slice U8) (h : s.val.length = N.val) :
    (a.from_slice s).val = s.val := by simp [Array.from_slice, h]
theorem block_slice (l : List U8) (k : ℕ) : bytes (List.slice (32 * k) (32 * k + 32) l) = block (bytes l) k := by
  simp [List.slice, block, bytes_take, bytes_drop]
/-- The parties below n other than a and b. -/
def othersTo (a b n : ℕ) : List ℕ := (List.range n).filter fun l => l ≠ a ∧ l ≠ b
theorem othersTo_succ (a b n : ℕ) : othersTo a b (n + 1) = othersTo a b n ++ if n ≠ a ∧ n ≠ b then [n] else [] := by
  simp only [othersTo, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : n ≠ a ∧ n ≠ b <;> simp [h]
theorem othersTo_length (a b n : ℕ) : (othersTo a b n).length ≤ n := by
  simpa [othersTo] using List.length_filter_le _ (List.range n)
theorem othersTo_lt {a b n : ℕ} (ha : a < 4) (hn : n < 4) (h : n ≠ a) : (othersTo a b n).length ≤ 2 := by
  have : (othersTo a b n).length ≤ (othersTo a a n).length := by
    simp only [othersTo, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun x _ hx => by simp_all
  refine this.trans ?_
  interval_cases a <;> interval_cases n <;> simp_all [othersTo, List.range_succ]
theorem mem_others {a b l : ℕ} : l ∈ others a b ↔ l < 4 ∧ l ≠ a ∧ l ≠ b := by simp [others]
theorem others_length_le {a : ℕ} (b : ℕ) (ha : a < 4) : (others a b).length ≤ 3 := by
  have : (others a b).length ≤ (others a a).length := by
    simp only [others, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun x _ hx => by simp_all
  refine this.trans ?_
  interval_cases a <;> simp [others, List.range_succ]
theorem putAll_snoc (h : Held) (keys : List (ℕ × ℕ)) (x : ℕ × ℕ) (body : Bytes) :
    h.putAll (keys ++ [x]) body = (h.putAll keys body).put x (block body keys.length) := by
  simp [Held.putAll, List.zipIdx_append]
theorem mem_needed {L : Listed} {j : ℕ} {x : ℕ × ℕ} :
    x ∈ needed L j ↔ (∃ h ∈ L, h.src = x.1) ∧ x.2 < 4 ∧ x.2 ≠ x.1 ∧ x.2 ≠ j := by
  obtain ⟨i, l⟩ := x
  simp only [needed, List.mem_flatMap, List.mem_map, mem_others, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hh, a, ha, rfl, rfl⟩; exact ⟨⟨h, hh, rfl⟩, ha⟩
  · rintro ⟨⟨h, hh, rfl⟩, ha⟩; exact ⟨h, hh, l, ha, rfl, rfl⟩
theorem mem_shared {L : Listed} {a b : ℕ} {x : ℕ × ℕ} :
    x ∈ shared L a b ↔ (∃ h ∈ L, h.src = x.1) ∧ x.1 ≠ x.2 ∧ x.2 < 4 ∧ x.2 ≠ a ∧ x.2 ≠ b := by
  obtain ⟨i, l⟩ := x
  simp only [shared, List.mem_flatMap, List.mem_map, mem_others, Prod.mk.injEq, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, h, ⟨hh, ne⟩, rfl, rfl⟩; exact ⟨⟨h, hh, rfl⟩, ne, ha⟩
  · rintro ⟨⟨h, hh, rfl⟩, ne, ha⟩; exact ⟨l, ha, h, ⟨hh, ne⟩, rfl, rfl⟩
theorem needed_length {L : Listed} (h : L.Fits) (j : ℕ) : (needed L j).length ≤ 12 := by
  have : (needed L j).length ≤ L.length * 3 := by
    rw [needed, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 3 fun x hx => ?_).trans (by simp)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    simpa using others_length_le j (h.2 g hg).1
  have := h.1; omega
theorem needed_lt {L : Listed} (h : L.Fits) {j : ℕ} {x : ℕ × ℕ} (hx : x ∈ needed L j) : x.1 < 4 ∧ x.2 < 4 := by
  obtain ⟨⟨g, hg, e⟩, h2, -⟩ := mem_needed.1 hx
  exact ⟨e ▸ (h.2 g hg).1, h2⟩
theorem shared_lt {L : Listed} (h : L.Fits) {a b : ℕ} {x : ℕ × ℕ} (hx : x ∈ shared L a b) : x.1 < 4 ∧ x.2 < 4 := by
  obtain ⟨⟨g, hg, e⟩, -, h2, -⟩ := mem_shared.1 hx
  exact ⟨e ▸ (h.2 g hg).1, h2⟩
theorem shared_length {L : Listed} (h : L.Fits) (a b : ℕ) : (shared L a b).length ≤ 16 := by
  have : (shared L a b).length ≤ (others a b).length * 4 := by
    rw [shared, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 4 fun x hx => ?_).trans (by simp)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    simpa using (List.length_filter_le _ _).trans h.1
  have : (others a b).length ≤ 4 := by simpa [others] using List.length_filter_le _ (List.range 4)
  omega
/-- On a list in increasing order, a dealer has one header. -/
theorem one_header {L : Listed} (hL : L.Pairwise (·.src < ·.src)) {g h : Header} (hg : g ∈ L) (hh : h ∈ L)
    (e : g.src = h.src) : g = h := by
  induction L with
  | nil => cases hg
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.1 hg with rfl | hg' <;> rcases List.mem_cons.1 hh with rfl | hh'
    · rfl
    · exact absurd e (ne_of_lt (hL.1 _ hh'))
    · exact absurd e.symm (ne_of_lt (hL.1 _ hg'))
    · exact ih hL.2 hg' hh'
theorem meets_iff {E : Setting} {L : Listed} (hL : L.Pairwise (·.src < ·.src)) {h : Header} (hh : h ∈ L) (l : ℕ) (b : Bytes) :
    E.Meets L (h.src, l) b ↔ E.entry h.src l b = h.table[l]! :=
  ⟨fun ⟨g, hg, e, x⟩ => one_header hL hg hh e ▸ x, fun x => ⟨h, hh, rfl, x⟩⟩
theorem toHeld_of {b : keygen.seeds.Bytes} {i l : ℕ} (hi : i < 4) (hl : l < 4) :
    toHeld b i l = if (b.held.val[i]!).val[l]! then some (bytes ((b.b.val[i]!).val[l]!).val) else none := by
  simp [toHeld, hi, hl]
theorem table_at (h : keygen.seeds.Header) {l : ℕ} (hl : l < 4) : (toHeader h).table[l]! = bytes (h.table.val[l]!).val := by
  have : l < h.table.val.length := by simpa using hl
  simp [toHeader, strings, List.getElem?_eq_getElem this]

end Take
end Refine.StatelessKeygen
