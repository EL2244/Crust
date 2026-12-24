import Rust.GlazeSamplesMember.Funs
import Refine.GlazeSamples.Statement.Desk
import Refine.GlazeSamples.Statement.Beside
import Refine.GlazeLasting.Proof.Desk
import Refine.GlazeJoined.Proof.Keys.Lists
import Refine.GlazeJoined.Proof.Sign.Answer
/-! # The handed messages at the coordinator -/
noncomputable section
namespace Refine.GlazeSamples.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open GlazeJoined GlazeJoined.Coord
open GlazeLasting.Desk (Summed link_val owned_get text_length erase_succ)
def rows (s : List (Vec (Vec U8))) : List (List Bytes) := s.map (owned ·.val)
/-- n rows of n messages, each under 2^32 bytes. -/
def Square (n : ℕ) (B : List (List Bytes)) : Prop := B.length = n ∧ ∀ x ∈ B, x.length = n ∧ ∀ m ∈ x, m.length < 2 ^ 32
theorem spanned_eq {b s : Slice U8} {x : Usize × Usize} (h : s.val = List.slice x.1.val x.2.val b.val) : bytes s.val = spanned (bytes b.val) x := by
  rw [h, spanned]; simp [List.slice, bytes_take, bytes_drop]
/-- The parts have n handed messages, and all have under 2^32 bytes. -/
def Small (n : ℕ) (x : Bytes × List Bytes) : Prop := x.1.length < 2 ^ 32 ∧ x.2.length = n ∧ ∀ m ∈ x.2, m.length < 2 ^ 32
end Refine.GlazeSamples.Desk

namespace Refine.GlazeSamples.Hub
open Classical
open Common (Bytes)
open GlazeJoined.Pool (framed)
open GlazeLasting (need)

theorem framed_length {n : ℕ} {y x} (h : framed n y = some x) : x.length = n ∧ ∀ m ∈ x, m.length < 2 ^ 16 := by
  have all (n : ℕ) : ∀ y z, (GlazeJoined.Sign.frames n).run y = some z → z.1.length = n ∧ ∀ m ∈ z.1, m.length < 2 ^ 16 := by
    induction n with
    | zero => rintro y z ⟨⟩; exact ⟨rfl, nofun⟩
    | succ n ih =>
      intro y z e
      rw [GlazeJoined.Sign.frames_succ] at e
      obtain ⟨u, e', e⟩ := Option.bind_eq_some_iff.1 e
      split at e <;> cases e
      have := (Rust.number_lt (u.2.take 2)).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le 2 _))
      exact ⟨by simp [(ih y u e').1], List.forall_mem_append.2 ⟨(ih y u e').2, by simp; omega⟩⟩
  unfold framed Glaze.Parse.all at h
  split at h <;> cases h
  exact all n y _ ‹_›
theorem kept (j n : ℕ) (hj : j < n) (x : List Bytes) (hx : x.length < n) (B : List (List Bytes)) (hB : B.length = n ∧ ∀ y ∈ B, y.length = n) :
    let C := x.zipIdx.foldl (fun b (m, k) => b.modify (if k < j then k else k + 1) (·.set j m)) B
    (C.length = n ∧ ∀ y ∈ C, y.length = n) ∧ ∀ r < n, ∀ i < n,
      (C[r]!)[i]! = if i = j ∧ r ≠ j ∧ (if r < j then r else r - 1) < x.length then x[if r < j then r else r - 1]! else (B[r]!)[i]! := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨hB, by simp⟩
  | append_singleton x m ih =>
    obtain ⟨⟨l1, l2⟩, ih⟩ := ih (by simp at hx; omega)
    simp only [List.length_append, List.length_singleton] at hx
    simp only [List.zipIdx_append, List.foldl_append, List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    generalize x.zipIdx.foldl _ B = C at l1 l2 ih ⊢
    refine ⟨⟨by simpa using l1, fun y hy => ?_⟩, fun r hr i hi => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      have := l2 _ (List.getElem_mem (show k < C.length by simpa using hk))
      rw [List.getElem_modify, apply_ite List.length, List.length_set, ite_self, this]
    have lr := l2 _ (List.getElem_mem (l1 ▸ hr : r < C.length))
    have := ih r hr i hi
    rw [getElem!_pos C r (l1 ▸ hr)] at this
    rw [getElem!_pos _ r (by simpa [l1] using hr), List.getElem_modify]
    generalize eq : (if x.length < j then x.length else x.length + 1) = q
    generalize et : (if r < j then r else r - 1) = t at this ⊢
    have link : (q = r ↔ t = x.length ∧ r ≠ j) := by split at eq <;> split at et <;> omega
    simp only [List.length_append, List.length_singleton]
    by_cases c : q = r
    · obtain ⟨rfl, e⟩ := link.1 c
      rw [if_pos c]
      by_cases d : i = j
      · subst d; simp [e, lr, hi]
      · rw [if_neg fun z => d z.1] at this ⊢
        rw [← this]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]
    · rw [if_neg c, this]
      by_cases d : i = j ∧ r ≠ j ∧ t < x.length
      · rw [if_pos d, if_pos (show i = j ∧ r ≠ j ∧ t < x.length + 1 from ⟨d.1, d.2.1, by omega⟩)]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left d.2.2]
      · rw [if_neg d, if_neg fun z : i = j ∧ r ≠ j ∧ t < x.length + 1 => d ⟨z.1, z.2.1, by have := mt link.2 c; have := z.2; omega⟩]
end Refine.GlazeSamples.Hub
