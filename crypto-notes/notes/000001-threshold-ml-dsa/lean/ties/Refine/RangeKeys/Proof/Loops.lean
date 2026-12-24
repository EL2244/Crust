import Refine.RangeKeys.Proof.Base
import Refine.Nilas.Proof.Wipe
/-! # Loops that push or rewrite, and arithmetic mod q -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow

/-- A loop that pushes one value at each turn. -/
theorem push_loop {T : Type} [Inhabited T]
    (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (n : Usize) (v : alloc.vec.Vec T) (h0 : v.val = [])
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ y x', P i.val y ∧ x'.val = x.val ++ [y] ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => r.val.length = n.val ∧ ∀ i < n.val, P i r.val[i]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = k ∧ ∀ i < k, P i x.val[i]!) _ 0#usize n v (by simp)
    ⟨by simp [h0], by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x hi e h1) ?_
    rintro _ ⟨y, x', hy, hx, rfl⟩
    refine ⟨_, rfl, by simp [hx, h1], fun j hj => ?_⟩
    rw [hx]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · have := h2 j c
      rwa [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos x.val j (by omega)]
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]; simpa [h1] using hy
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ c => ⟨x, c, h⟩

/-- A loop over a slice that rewrites place i at turn i. -/
theorem rewrite_loop {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T)))
    (P : ℕ → T → Prop) (s : Slice T)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < s.val.length → nextOf it = ok (some i, it') →
      x.val.length = s.val.length → x.val[i.val]! = s.val[i.val]! →
      body (it, x) ⦃ r => ∃ y x', P i.val y ∧ x'.val = x.val.set i.val y ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, s.len⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ i < s.val.length, P i r.val[i]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ i < k, P i x.val[i]!) ∧
    ∀ i, k ≤ i → x.val[i]! = s.val[i]!) _ 0#usize s.len s (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    have hi' : i.val < s.val.length := by simpa using hi
    refine spec_mono (hs i it it' x hi' e h1 (h3 _ le_rfl)) ?_
    rintro _ ⟨y, x', hy, hx, rfl⟩
    refine ⟨_, rfl, by simp [hx, h1], fun j hj => ?_, fun j hj => ?_⟩
    · rw [hx]
      by_cases c : j = i.val
      · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (h1 ▸ hi')] using hy
      · have := h2 j (by omega)
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · have := h3 j (by omega)
      rw [hx]
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show i.val ≠ j by omega)] using this
  · rintro it it' x e ⟨h1, h2, -⟩
    exact spec_mono (hd it it' x e) fun _ c => ⟨x, c, h1, by simpa using h2⟩

theorem red_of_get {l : List U32} (h : ∀ i < l.length, (l[i]!).val < q) : Red l := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simpa [hi] using h i hi
theorem fq_eq_map {l : List U32} {n : ℕ} {f : ℕ → Fq} (hl : l.length = n) (h : ∀ i < n, ((l[i]!).val : Fq) = f i) :
    fq l = (List.range n).map f := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have hi : i < l.length := by simpa using h1
  have := h i (hl ▸ hi)
  simpa [fq, hi] using this
theorem list_ext! {α : Type} [Inhabited α] {a b : List α} (hl : a.length = b.length) (h : ∀ i < a.length, a[i]! = b[i]!) :
    a = b := List.ext_getElem hl fun i h1 h2 => by simpa [h1, h2] using h i h1
theorem range_map_get {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  simp [h]
theorem cut_get {α : Type} [Inhabited α] (l : List α) (a n i : ℕ) (h : i < n) : (cut l a n)[i]! = l[a + i]! := by
  simp [cut, List.getElem!_eq_getElem?_getD, h]

theorem add_q (a b : U32) (ha : a.val < q) (hb : b.val < q) :
    mldsa.ring.add a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val + b.val ⦄ := Refine.Mldsa.add_spec a b ha hb
theorem sub_q (a b : U32) (ha : a.val < q) (hb : b.val < q) :
    mldsa.ring.sub a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val - b.val ⦄ := Refine.Mldsa.sub_spec a b ha hb
theorem mul_q (a b : U32) (ha : a.val < q) (hb : b.val < q) :
    mldsa.ring.mul a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val * b.val ⦄ := Refine.Mldsa.mul_spec a b ha hb
theorem reduce_q (x : U64) (h : x.val < 2 ^ 52) : mldsa.ring.reduce x ⦃ r => r.val < q ∧ (r.val : Fq) = x.val ⦄ :=
  spec_mono (Refine.Mldsa.reduce_spec x h) fun r hr => by
    have e : r.val = x.val % q := hr
    exact ⟨e ▸ Nat.mod_lt _ (by decide), by rw [e, ZMod.natCast_mod]⟩
theorem lot_len : shape.LOT ⦃ r => r.val = 1314 ⦄ := by
  unfold shape.LOT
  simp only [shape.SEED]
  step*
instance clears8 : Refine.Nilas.Clears (range_keys.zeroize.Zeroize.Blanket range_keys.U8.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance clears32 : Refine.Nilas.Clears (range_keys.zeroize.Zeroize.Blanket range_keys.U32.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance clearsI32 : Refine.Nilas.Clears (range_keys.zeroize.Zeroize.Blanket range_keys.I32.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance clears64 : Refine.Nilas.Clears (range_keys.zeroize.Zeroize.Blanket range_keys.U64.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance clearsArray {Z : Type} (N : Usize) (inst : zeroize.Zeroize Z) [Refine.Nilas.Clears inst] :
    Refine.Nilas.Clears (range_keys.Array.Insts.ZeroizeZeroize N inst) := ⟨fun a => Refine.Nilas.array_zeroize_spec inst a⟩
instance clearsVec {Z : Type} (inst : zeroize.Zeroize Z) [Refine.Nilas.Clears inst] :
    Refine.Nilas.Clears (range_keys.alloc.vec.Vec.Insts.ZeroizeZeroize inst) := ⟨fun a => Refine.Nilas.vec_zeroize_spec inst a⟩

end Refine.RangeKeys
