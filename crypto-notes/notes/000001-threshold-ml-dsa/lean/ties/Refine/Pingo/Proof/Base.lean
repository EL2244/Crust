import Refine.Pingo.Statement.Values
import Rust.Std.Spec
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Scalar
/-! # Small shared facts -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (xorBlock) in
/-- Five short calls, which Proof.Bodies shows to meet these laws. -/
structure Laws : Prop where
  xof : ∀ s l, Named s l → ∀ p : Slice (Slice U8), (∀ b ∈ p.val, b.length < 2 ^ 61) →
    hash.xof s p ⦃ r => Gives r (stream cshake l (parts p.val)) 0 ⦄
  next : ∀ x, stream.Four.next x ⦃ w y => stream.permute x.state x.between = .ok (y.state, y.between) ∧ w.val = y.state.val.take 17 ⦄
  start : ∀ x st seeds groups, stream.Four.start x st seeds groups ⦃ y => ∀ l < 4,
    lane y.state l = xorBlock (Mldsa.st st) (bytes (seeds.val[l]!).val ++ le 8 (groups.val[l]!).val) ⦄
  turn : ∀ (s : seeds.Seeds) (b : seeds.Batch) room, (∀ i ∈ b.sets.val, i.val < s.seeds.length ∧ i.val < s.groups.length) →
    seeds.Seeds.start s b room ⦃ r => r.start = room.start ∧ r.words = room.words ∧ ∀ l < 4, let i := (b.sets.val[l]!).val
      lane r.four.state l = xorBlock (Mldsa.st room.start) (bytes (s.seeds.val[i]!).val ++ le 8 (s.groups.val[i]!).val) ⦄
  weights : ∀ {T f} (π : Places T F) (j : Fin T) (l : List (Sets T f)) (t me : Usize) (sets : Slice U32), Counts π → T ≤ 17 →
    t.val = T → me.val = j → (∀ U ∈ l, j ∉ U.1) → nats sets.val = l.map (word ·.1) →
    seeds.weights t me sets ⦃ r => (∀ x ∈ r, Weighs π j l x.1.val x.2) ∧ (SizesOfRow T f → l.Nodup → r.isSome) ⦄

@[step] theorem box_spec {T : Type} (x : T) : @pingo.core.hint.black_box T T Boxed.value x ⦃ r => r = x ⦄ := by
  simp [pingo.core.hint.black_box, Boxed.box]
theorem Words64.max (h : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, h]
theorem Is.canon {x v} (h : Is x v) : Canon x := h.1
theorem Holds.length {l v} (h : Holds l v) : l.length = v.length := by rw [← h.2, List.length_map]
theorem Holds.get {l v} (h : Holds l v) (i : ℕ) (hi : i < l.length) : Is l[i] v[i]! := by
  refine ⟨h.1 _ (List.getElem_mem hi), ?_⟩
  rw [← h.2, getElem!_pos _ _ (by simpa using hi), List.getElem_map]
theorem Holds.snoc {l v x y} (h : Holds l v) (hx : Is x y) : Holds (l ++ [x]) (v ++ [y]) :=
  ⟨fun w hw => (List.mem_append.1 hw).elim (h.1 w) fun e => (List.mem_singleton.1 e) ▸ hx.1, by simp [h.2, hx.2]⟩
/-- The labels of the crate. -/
theorem named (l : String) (h : l ∈ ["pingo/pool", "pingo/list", "pingo/turn", "pingo/leaf", "pingo/commit", "pingo/sum", "pingo/content",
    "pingo/cover", "pingo/view", "pingo/lock", "pingo/node", "pingo/fold"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩

end Refine.Pingo
