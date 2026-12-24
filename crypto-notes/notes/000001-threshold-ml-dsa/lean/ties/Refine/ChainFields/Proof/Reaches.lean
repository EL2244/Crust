import Refine.ChainFields.Statement
import Rust.Std.Spec
/-! # A seed that passes comes from the opening of a row -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_fields Spec Classical
open Common (Bytes)

theorem ob {α β : Type} {m : Result α} {k : α → Result β} {d} (h : (m >>= k) = .ok d) : ∃ a, m = .ok a ∧ k a = .ok d := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | _ => simp at h
theorem oi {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem row_mem {l : alloc.vec.Vec varve.table.Row} {i rw}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) l i = ok rw) : rw ∈ l.val := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h
  · simp at h
  · rename_i x e; cases oi h; exact List.mem_of_getElem? e
theorem from_val {l : alloc.vec.Vec U16} {s : Slice U16}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U16) l ⟨varve.setup.WIDTH⟩ = ok s) :
    s.val = l.val.drop 21 := by
  have hW : varve.setup.WIDTH.val = 21 := by unfold varve.setup.WIDTH; rfl
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases oi h; simp [hW]; rfl
  · simp at h

theorem reaches [Ext] : Reaches := by
  intro s epoch view c v h
  unfold votes.Side.verify at h
  split at h
  · cases oi h
  obtain ⟨o, -, h⟩ := ob h
  split at h
  · obtain ⟨b, -, h⟩ := ob h
    split at h
    · obtain ⟨b, -, h⟩ := ob h
      split at h <;> cases oi h
    · cases oi h
  · rename_i p hh hp
    refine ⟨p, hh, hp, ?_⟩
    split at h
    · obtain ⟨b, -, h⟩ := ob h
      split at h
      · obtain ⟨b, -, h⟩ := ob h
        split at h <;> cases oi h
      · cases oi h
    · rename_i row
      simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref] at h
      obtain ⟨a, e, h⟩ := ob h; cases oi e
      obtain ⟨_, e, h⟩ := ob h; cases oi e
      obtain ⟨_, e, h⟩ := ob h; cases oi e
      obtain ⟨o1, s1, h⟩ := ob h
      obtain ⟨cf, e, h⟩ := ob h
      cases o1 with
      | none => cases oi e; cases oi h
      | some vs =>
        cases oi e
        obtain ⟨_, e, h⟩ := ob h; cases oi e
        obtain ⟨_, e, h⟩ := ob h; cases oi e
        obtain ⟨o2, s2, h⟩ := ob h
        obtain ⟨cf, e, h⟩ := ob h
        cases o2 with
        | none => cases oi e; cases oi h
        | some fs =>
          cases oi e
          obtain ⟨_, e, h⟩ := ob h; cases oi e
          obtain ⟨o3, e3, h⟩ := ob h
          obtain ⟨cf, e, h⟩ := ob h
          cases o3 with
          | none => cases oi e; cases oi h
          | some x =>
            cases oi e
            obtain ⟨seed, tail⟩ := x
            unfold votes.Prepared.open at e3
            obtain ⟨rw, er, e3⟩ := ob e3
            obtain ⟨_, e, e3⟩ := ob e3; cases oi e
            obtain ⟨o4, e4, e3⟩ := ob e3
            obtain ⟨cf, e, e3⟩ := ob e3
            cases o4 with
            | none => cases oi e; cases oi e3
            | some y =>
              cases oi e
              obtain ⟨sd, val⟩ := y
              obtain ⟨rest, e5, e3⟩ := ob e3
              obtain ⟨tl, e6, e3⟩ := ob e3
              obtain ⟨_, e7, e3⟩ := ob e3
              cases oi e7
              cases oi e3
              dsimp only at h
              split at h
              · cases oi h
              · rename_i named hn
                obtain ⟨b, eb, h⟩ := ob h
                split at h
                · rename_i hb
                  obtain ⟨b1, e8, h⟩ := ob h
                  split at h
                  · rename_i hb1
                    cases oi h
                    rw [Rust.array_eq] at eb
                    cases oi eb
                    cases oi e8
                    exact ⟨rw, row_mem er, _, _, _, s1, s2, e4, rfl, by rw [hn, of_decide_eq_true hb], rest, tl, from_val e5, e6, rfl,
                      of_decide_eq_true hb1⟩
                  · cases oi h
                · cases oi h
  · obtain ⟨b, -, h⟩ := ob h
    split at h
    · obtain ⟨b, -, h⟩ := ob h
      split at h <;> cases oi h
    · cases oi h

open Refine.Seed Refine.Seed.Bridge in
theorem genuine : Genuine := by
  intro X p Pr G Col _ A k w ct z σ O t epoch members hh e view c v fin no h row asked
  obtain ⟨p', hh', hp, rw, hrw, vs, fs, o, e1, e2, e3, e4, -, rest, tail, e5, e6, e7, -⟩ := reaches _ e view c v h
  cases hp
  by_contra hne
  refine no ⟨_, O, t, p.table, fin, rw, hrw, view, vs.deref, fs.deref, o, e3, ?_, fun ⟨r, D, a, b, d⟩ =>
    hne ⟨r, D, a, e4 ▸ d, rest, tail, by rw [e5, ← b]; exact List.map_drop, e6, e7⟩⟩
  simpa only [Slice.length, Rust.deref_val] using asked vs fs e1 e2

end Refine.ChainFields
