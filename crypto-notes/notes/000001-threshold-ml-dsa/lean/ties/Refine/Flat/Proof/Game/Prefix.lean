import Refine.Flat.Proof.Game.Cells
/-! # No frame at 142 bits begins another -/
namespace Refine.Flat
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Refine.Aggregate
open Aggregate.Iop.Entries (Bytes)

theorem frame_kinds (z : Refine.Flat.In ⊕ (Fin 8 → Fin 256)) (j : ℕ) (h : 8 * j < cells.withStreams.width z) :
    (∃ c : Refine.Aggregate.In, 8 * j < Refine.Aggregate.width c ∧ cells.withStreams.frame z j = frame c j) ∨
    (∃ (lab : String) (k : Fin 8 → Word) (ws : List Word), (lab = "aggregate/flat-name" ∨ lab = "aggregate/flat-keys") ∧
      ws.length ≤ 262144 ∧ cells.withStreams.frame z j = pad lab ++ (bytesOf (List.ofFn k) ++ (le 8 ws.length ++ bytesOf ws))) ∨
    (∃ t : Bytes, t.length = 80 ∧ cells.withStreams.frame z j = pad "aggregate/flat-pair" ++ t) := by
  rcases z with c | α
  · have h' : 8 * j < cells.width c := h
    rcases Framing.named_cases (Φ := rounds) (words := (·.1)) Keyed.no_list c (Nat.zero_lt_of_lt h') with ⟨l, rfl⟩ | ⟨e1, e2, -⟩
    · refine .inr (.inl ⟨_, _, l.2.1, ?_, words_lt l.2, Framing.list_frame (Φ := rounds) (words := (·.1)) l j⟩)
      obtain ⟨_ | nm, l⟩ := l
      exacts [.inl rfl, .inr rfl]
    · exact .inl ⟨(c.1, unnamed c.2), (h'.trans_eq e2).trans_le (rounds_le _), e1 j⟩
  · refine .inr (.inr ⟨bytesOf (List.ofFn (0 : Fin 8 → Word)) ++ (le 4 j ++ (le 4 1 ++ List.ofFn α)), by simp, ?_⟩)
    simp only [Framing.withStreams, begun_eq, List.append_assoc]

theorem outer_labels (c : Refine.Aggregate.In) : labelOf c = "aggregate/id" ∨ labelOf c = "aggregate/outer-key" ∨ labelOf c = "aggregate/outer-round" ∨
    labelOf c = "aggregate/outer-tree" := by unfold labelOf; split <;> simp

theorem same_head {a b s : Bytes} (h : a ++ s = b) (ha : 64 ≤ a.length) : a.take 64 = b.take 64 := by
  rw [← h, List.take_append_of_le_length ha]

theorem prefix_free (z z' : Refine.Flat.In ⊕ (Fin 8 → Fin 256)) (j j' : ℕ) (s : Bytes) (h1 : 8 * j < cells.withStreams.width z)
    (h2 : 8 * j' < cells.withStreams.width z') (h : cells.withStreams.frame z j ++ s = cells.withStreams.frame z' j') :
    s.length = 0 := by
  have qq (lab : String) (hl : lab = "aggregate/flat-name" ∨ lab = "aggregate/flat-keys") : (pad lab).length = 64 :=
    hl.elim (fun e => e ▸ pad_name) fun e => e ▸ pad_keys
  have p3 := Framing.pad_pair
  rcases frame_kinds z j h1 with ⟨c, w, e⟩ | ⟨lab, k, ws, hl, hw, e⟩ | ⟨t, ht, e⟩ <;>
    rcases frame_kinds z' j' h2 with ⟨c', w', e'⟩ | ⟨lab', k', ws', hl', hw', e'⟩ | ⟨t', ht', e'⟩ <;> rw [e, e'] at h
  · exact frame_rest w w' h
  · have := same_head h (frame_ge (by omega))
    rw [frame_take (by omega), List.take_left' (qq lab' hl')] at this
    rcases outer_labels c with a | a | a | a <;> rcases hl' with rfl | rfl <;> rw [a] at this <;> exact absurd this (by decide)
  · have := same_head h (frame_ge (by omega))
    rw [frame_take (by omega), List.take_left' p3] at this
    rcases outer_labels c with a | a | a | a <;> rw [a] at this <;> exact absurd this (by decide)
  · have q : (pad lab).length = 64 := qq lab hl
    have := same_head h (by simp [q])
    rw [frame_take (by omega), List.take_left' q] at this
    rcases outer_labels c' with a | a | a | a <;> rcases hl with rfl | rfl <;> rw [a] at this <;> exact absurd this (by decide)
  · have q : (pad lab).length = 64 := qq lab hl
    have q' : (pad lab').length = 64 := qq lab' hl'
    have hlen := congrArg List.length h
    simp only [List.append_assoc] at h
    obtain ⟨-, h⟩ := List.append_inj h (q.trans q'.symm)
    obtain ⟨-, h⟩ := key_app h
    obtain ⟨e, -⟩ := le_app (by omega) (by omega) h
    simp only [List.length_append, q, q', bytesOf_length, le_length, List.length_ofFn, e] at hlen
    omega
  · have q : (pad lab).length = 64 := qq lab hl
    have := same_head h (by simp [q])
    rw [List.take_left' q, List.take_left' p3] at this
    rcases hl with rfl | rfl <;> exact absurd this (by decide)
  · have := same_head h (by simp [p3])
    rw [frame_take (by omega), List.take_left' p3] at this
    rcases outer_labels c' with a | a | a | a <;> rw [a] at this <;> exact absurd this (by decide)
  · have q' : (pad lab').length = 64 := qq lab' hl'
    have := same_head h (by simp [p3])
    rw [List.take_left' q', List.take_left' p3] at this
    rcases hl' with rfl | rfl <;> exact absurd this (by decide)
  · have hlen := congrArg List.length h
    simp only [List.length_append, ht, ht'] at hlen
    omega

end Refine.Flat
