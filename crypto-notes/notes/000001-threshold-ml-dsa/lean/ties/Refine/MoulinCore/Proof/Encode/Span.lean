import Refine.MoulinCore.Proof.Encode.Encode
/-! # Spans, numbers and digests within bytes -/
namespace Refine.Moulin
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Refine.Moulin.Code ControlFlow
open Common (Bytes Dig)
open Refine.Moulin.Turns (span_loop)

theorem Parts.length {y l p} (h : Parts y l p) : l.length = p.length := h.length_eq
theorem Parts.get {y l p} (h : Parts y l p) (i : ℕ) (hi : i < l.length) : SpanIs y l[i] (p.getD i []) := by
  have hp : i < p.length := h.length ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  exact List.Forall₂.get h hi hp
theorem Parts.snoc {y l p a s} (h : Parts y l p) (e : SpanIs y a s) : Parts y (l ++ [a]) (p ++ [s]) :=
  List.rel_append h (.cons e .nil)
/-- A span gives the bytes that lie in it. -/
theorem Code.of_spec (a : hash.Span) (b : Slice U8) {s : Bytes} (h : SpanIs (Rust.bytes b.val) a s) :
    hash.Span.of a b ⦃ r => Rust.bytes r.val = s ⦄ := by
  obtain ⟨h1, h2, rfl⟩ := h
  rw [Rust.bytes_length] at h2
  unfold hash.Span.of
  step as ⟨r, er, _⟩
  rw [er, vb_between]
theorem Code.part_bind {β : Type} {b : Slice U8} {l : Slice hash.Span} {p : List Bytes} (h : Parts (Rust.bytes b.val) l.val p) (i : Usize)
    (hi : i.val < p.length) {f : Slice U8 → Result β} {post : β → Prop} (k : ∀ s : Slice U8, Rust.bytes s.val = p.getD i.val [] → f s ⦃ post ⦄) :
    (do let a ← Slice.index_usize l i; let s ← hash.Span.of a b; f s) ⦃ post ⦄ := by
  have := h.length
  step as ⟨a, ea⟩
  exact spec_bind (of_spec a b (ea ▸ h.get i.val _)) k
theorem Code.vec_part_bind {β : Type} {b : Slice U8} {l : alloc.vec.Vec hash.Span} {p : List Bytes} (h : Parts (Rust.bytes b.val) l.val p)
    (i : Usize) (hi : i.val < p.length) {f : Slice U8 → Result β} {post : β → Prop}
    (k : ∀ s : Slice U8, Rust.bytes s.val = p.getD i.val [] → f s ⦃ post ⦄) :
    (do let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span) l i
        let s ← hash.Span.of a b; f s) ⦃ post ⦄ := by
  have := h.length
  step as ⟨a, ea⟩
  exact spec_bind (of_spec a b (ea ▸ h.get i.val _)) k

@[step] theorem Code.number_spec (d : Slice U8) (h : d.val.length ≤ 8) : hash.number d ⦃ r => r.val = highFirst (Rust.bytes d.val) ⦄ := by
  unfold hash.number hash.number_loop
  refine span_loop _ (fun k (x : U64) => x.val = highFirst (Rust.bytes (d.val.take k))) _ _ _ _ (Nat.zero_le _) rfl ?_ ?_
  · intro i it it' x hi e hx
    have hi' : i.val < d.val.length := hi
    have lt := highFirst_lt (Rust.bytes (d.val.take i.val))
    have : 256 ^ (Rust.bytes (d.val.take i.val)).length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by simp; omega)
    simp only [hash.number_loop.body, e, bind_tc_ok]
    step as ⟨y, hy, _⟩
    step as ⟨c, hc⟩
    step as ⟨z, hz⟩
    step as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    have hy' : y.val = 2 ^ 8 * x.val := by
      rw [hy, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; norm_num; omega)]; exact Nat.mul_comm ..
    have hz' : z.val = c.val := by scalar_tac
    rw [List.take_succ_eq_append_getElem hi', Rust.bytes_append, Rust.bytes_cons, Rust.bytes_nil, highFirst_snoc, ← hx, ← hc, hr, UScalar.val_or, hy',
      hz', ← Nat.two_pow_add_eq_or_of_lt (byte c).isLt, byte_val]
    omega
  · intro it it' x e hx
    simp only [hash.number_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using hx⟩

/-- digest takes just the strings of 64 bytes. -/
@[step] theorem digest_spec (s : Slice U8) :
    hash.digest s ⦃ r => r.elim (s.val.length ≠ 64) fun a => a.val = s.val ⦄ := by
  unfold hash.digest core.array.TryFromArrayCopySlice.try_from
  split <;> simp_all [core.result.Result.ok]
end Refine.Moulin
