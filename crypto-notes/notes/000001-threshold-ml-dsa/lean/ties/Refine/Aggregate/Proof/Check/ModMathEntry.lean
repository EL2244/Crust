import Aggregate.Outer.Proof.Indices.Cover
import Aggregate.Outer.Statement.Reader
import Refine.Aggregate.Proof.Check.MathEntry
open Aggregate.Iop.Mod.Indices Refine.Aggregate

open Finset

namespace Aggregate.Reader.Mod
open Refine.Aggregate.Math.Check
open Aggregate.Iop.Entries (Entry)

theorem _root_.Refine.Aggregate.indices_eq (s : Shape) (n t : ℕ) : min (n - t * s.H) s.H = s.keysIn n t := by
  rw [Class.keysIn, min_comm, mul_comm]

theorem _root_.Refine.Aggregate.words_mul {s : Shape} {n : ℕ} (h : s.Holds n) : 64 * (2 ^ s.ln / 64) = 2 ^ s.ln :=
  Nat.mul_div_cancel' (by simpa using Nat.pow_dvd_pow 2 (show 6 ≤ s.ln by have := h.1; omega))

theorem _root_.Refine.Aggregate.wide_mul {s : Shape} {n : ℕ} (h : s.Holds n) : 64 * (2 ^ s.lc / 64) = 2 ^ s.lc :=
  Nat.mul_div_cancel' (by simpa using Nat.pow_dvd_pow 2 (show 6 ≤ s.lc by have := h.1; have := h.2.1; omega))

theorem _root_.Refine.Aggregate.indices_le {s : Shape} {n : ℕ} (h : s.Holds n) (t : ℕ) :
    s.keysIn n t ≤ 64 * (2 ^ s.ln / 64) := by
  rw [words_mul h]; exact (min_le_left _ _).trans Class.H_le

theorem _root_.Refine.Aggregate.n_le {s : Shape} {n : ℕ} (h : s.Holds n) : n ≤ 64 * (2 ^ s.lc / 64) := by
  rw [wide_mul h, Class.pow_lc h]
  exact h.2.2.trans (Nat.mul_le_mul_right _ Class.H_le)

theorem _root_.Refine.Aggregate.step4_iff (s : Shape) (n first : ℕ) (map : List ℕ) :
    s.Step4 n (entryFrom first map) ↔ Kept map (s.keysIn n (first % 16)) map.length ∧
      #(bitSet 8 map) ≠ 0 ∧ #(bitSet 8 map) ≤ 2 ^ s.ln - 64 := by
  rw [kept_iff, card_ne_zero]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨o, ho⟩ := h.2.1
  exact lt_of_le_of_lt (Nat.zero_le _) (h.1 o ho)

theorem _root_.Refine.Aggregate.indices_lt {s : Shape} {n : ℕ} {e : Entry} (h : s.Step4 n e) :
    ∀ j ∈ s.named e, j < n := by
  intro j hj
  obtain ⟨o, ho, rfl⟩ := mem_image.1 hj
  exact (Class.lt_indices.1 (h.2.1 o ho)).2

theorem _root_.Refine.Aggregate.sort_indices (s : Shape) (e : Entry) :
    (s.named e).sort (· ≤ ·) = (e.bm.sort (· ≤ ·)).map (s.index e.t) :=
  sort_eq_of_rising ((sort_rising _).map _ fun a b h => by unfold Class.index; omega)
    fun x => by simp [Class.named]

theorem _root_.Refine.Aggregate.bitSet_copy {s : Shape} {n : ℕ} (h : s.Holds n) {e : Entry} (he : s.Step4 n e)
    {bits u : List ℕ} (hb : bitSet 64 bits = e.bm) (hu : u.length = 2 ^ s.lc / 64) :
    bitSet 64 (copyTo bits u (e.t * (s.H / 8)) (s.H / 8)) = bitSet 64 u ∪ s.named e := by
  have h8 : 8 * (s.H / 8) = s.H := Nat.mul_div_cancel' (Class.eight_dvd h)
  have ht : 8 * (e.t * (s.H / 8)) = s.H * e.t := by rw [mul_left_comm, h8, mul_comm]
  ext p
  rw [mem_copyTo, mem_union, h8, ht, hb, hu]
  apply or_congr_right
  constructor
  · rintro ⟨_, o, _, a2, rfl⟩
    exact mem_image.2 ⟨o, a2, rfl⟩
  · intro hp
    have := indices_lt he p hp
    obtain ⟨o, ho, rfl⟩ := mem_image.1 hp
    exact ⟨lt_of_lt_of_le this (n_le h), o, (Class.lt_indices.1 (he.2.1 o ho)).1, ho, rfl⟩

theorem _root_.Refine.Aggregate.copy_index {s : Shape} {n : ℕ} (h : s.Holds n) {i : ℕ} (hi : i < s.H / 8) :
    i / 8 < 2 ^ s.ln / 64 := by
  have := words_mul h
  have := Class.H_le (s := s)
  omega

def _root_.Refine.Aggregate.unionTo (s : Shape) (es : ℕ → Entry) (P : ℕ → Prop) [DecidablePred P] (m : ℕ) : Finset ℕ :=
  {c ∈ range m | P c}.biUnion fun c => s.named (es c)

section
variable (s : Shape) (es : ℕ → Entry) (P : ℕ → Prop) [DecidablePred P]

@[simp] theorem _root_.Refine.Aggregate.unionTo_zero : unionTo s es P 0 = ∅ := by simp [unionTo]

theorem _root_.Refine.Aggregate.mem_unionTo (m j : ℕ) : j ∈ unionTo s es P m ↔ ∃ c < m, P c ∧ j ∈ s.named (es c) := by
  simp [unionTo, and_assoc]

theorem _root_.Refine.Aggregate.unionTo_succ (m : ℕ) : unionTo s es P (m + 1) =
    if P m then unionTo s es P m ∪ s.named (es m) else unionTo s es P m := by
  ext j
  rw [mem_unionTo, Nat.exists_lt_succ_right, ← mem_unionTo]
  split_ifs with h <;> simp [h]

theorem _root_.Refine.Aggregate.unionTo_all (m : ℕ) :
    unionTo s es (fun _ => True) m = (range m).biUnion fun c => s.named (es c) := by
  simp [unionTo]

theorem _root_.Refine.Aggregate.unionTo_lt {n m : ℕ} (h : ∀ c < m, s.Step4 n (es c)) : ∀ j ∈ unionTo s es P m, j < n := by
  intro j hj
  obtain ⟨c, hc, _, hj⟩ := (mem_unionTo s es P m j).1 hj
  exact indices_lt (h c hc) j hj
end

end Aggregate.Reader.Mod
