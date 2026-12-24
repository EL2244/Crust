import Refine.Mldsa.Proof.Pack
import Refine.Mldsa.Proof.Params
/-! # Writes into a byte string -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

theorem simpleBitPack_mask (w : R) (y : ℕ) : simpleBitPack w (2 ^ bitlen y - 1) = simpleBitPack w y := by
  rw [simpleBitPack, bitlen_mask, simpleBitPack]

variable {u v w : List U8} {i : ℕ} {x y : Bytes}
theorem Written.nil (v : List U8) (h : i ≤ v.length) : Written v v i [] := ⟨by simp, h⟩
/-- Two writes end to end are one write. -/
theorem Written.append (h : Written v u i x) {j : ℕ} (h' : Written w v j y) (hj : j = i + x.length) :
    Written w u i (x ++ y) := by
  have l := h.length
  have b := h.2
  have b' := h'.2
  subst hj
  refine ⟨?_, by rw [List.length_append]; omega⟩
  have e : ((bytes u).take i ++ x).length = i + x.length := by simp; omega
  rw [h'.1, h.1, List.take_left' e, ← List.drop_drop, List.drop_left' e, List.drop_drop]
  simp [add_assoc]
theorem Written.take (h : Written w v 0 x) : bytes (w.take x.length) = x := by
  rw [bytes_take, h.1]; simp
theorem Written.whole (h : Written w v 0 x) (l : x.length = v.length) : bytes w = x := by
  rw [h.1]; simp [l]
theorem take_succ_flatMap {α : Type} {n : ℕ} (v : Vector α n) (f : α → Bytes) (r : ℕ) (hr : r < n) :
    (v.toList.take (r + 1)).flatMap f = (v.toList.take r).flatMap f ++ f v[r] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hr)]; simp
theorem length_take_flatMap {α : Type} {n m : ℕ} (v : Vector α n) (f : α → Bytes) (hf : ∀ a, (f a).length = m) (r : ℕ)
    (hr : r ≤ n) : ((v.toList.take r).flatMap f).length = m * r := by
  induction r with
  | zero => simp
  | succ r ih => rw [take_succ_flatMap _ _ _ hr, List.length_append, ih (by omega), hf]; ring
/-- A write inside an earlier write replaces that part. -/
theorem Written.inside {a b c : Bytes} (h : Written v u i (a ++ b ++ c)) {j : ℕ} (h' : Written w v j y)
    (hj : j = i + a.length) (hl : y.length = b.length) : Written w u i (a ++ y ++ c) := by
  have l := h.length
  have t := h.2
  subst hj
  simp only [List.length_append] at t
  refine ⟨?_, by simp only [List.length_append]; omega⟩
  have e : ((bytes u).take i ++ a).length = i + a.length := by simp; omega
  have f : bytes v = ((bytes u).take i ++ a) ++ (b ++ (c ++ (bytes u).drop (i + (a ++ b ++ c).length))) := by
    rw [h.1]; simp only [List.append_assoc]
  rw [h'.1, f, List.take_left' e, ← List.drop_drop, List.drop_left' e, hl, List.drop_left]
  simp only [List.append_assoc, List.length_append, hl]
theorem written_set (s : Slice U8) (j : Usize) (b : U8) (h : j.val < s.val.length) :
    Written (s.set j b).val s.val j.val [byte b] :=
  ⟨by rw [Slice.set_val_eq, List.set_eq_take_append_cons_drop, if_pos h]; simp [bytes_take, bytes_drop], h⟩

open ControlFlow in
/-- A loop whose turn i writes f v[i], of m bytes, at base + m i. -/
theorem write_loop {α : Type} {n : ℕ} (v : Vector α n) (f : α → Bytes) (m base : ℕ) (hf : ∀ a, (f a).length = m)
    (body : Span × Slice U8 → Result (ControlFlow (Span × Slice U8) (Slice U8))) (k : Usize) (hk : k.val = n)
    (y : Slice U8) (hy : base ≤ y.val.length)
    (hs : ∀ (i : Usize) it it' (s : Slice U8) (hi : i.val < n), nextOf it = ok (some i, it') → s.val.length = y.val.length →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ Written s'.val s.val (base + m * i.val) (f v[i.val]) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) ⦃ r => r = done s ⦄) :
    loop body (⟨0#usize, k⟩, y) ⦃ r => Written r.val y.val base (v.toList.flatMap f) ⦄ := by
  refine index_loop body (fun j s => Written s.val y.val base ((v.toList.take j).flatMap f)) _ _ _ _ (by simp)
    (Written.nil _ hy) (fun i it it' s hi e ih => ?_) fun it it' s e ih => ?_
  · refine spec_mono (hs i it it' s (hk ▸ hi) e ih.length) fun _ ⟨s', e', h⟩ => ⟨s', e', ?_⟩
    rw [take_succ_flatMap _ _ _ (hk ▸ hi)]
    exact ih.append h (by rw [length_take_flatMap v f hf _ (by omega)])
  · rw [hk, List.take_of_length_le (by simp)] at ih
    exact spec_mono (hd it it' s e) fun _ h => ⟨s, h, ih⟩

open ControlFlow in
/-- A loop whose turn i writes place i of a slice. -/
theorem slice_fill {T : Type} [Inhabited T] (P : ℕ → T → Prop)
    (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (k : Usize) (s : Slice T)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < k.val → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) (hk : k.val ≤ s.val.length) :
    loop body (⟨0#usize, k⟩, s) ⦃ r => (∀ j < k.val, P j r.val[j]!) ∧ SameFrom k.val r.val s.val ⦄ := by
  refine index_loop body (fun n x => (∀ j < n, P j x.val[j]!) ∧ SameFrom n x.val s.val) _ _ _ _ (by simp)
    ⟨by simp, rfl, rfl⟩ (fun i it it' x hi e ⟨h1, h2, h3⟩ => ?_) fun it it' x e ih =>
      spec_mono (hd it it' x e) fun _ h => ⟨x, h, ih⟩
  refine spec_mono (hs i it it' x hi e h2) fun _ ⟨v, hv, e'⟩ => ⟨_, e', fun j hj => ?_, by simpa using h2, ?_⟩
  · rw [Slice.set_val_eq]
    by_cases c : j = i.val
    · rwa [c, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
    · have := h1 j (by omega)
      simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
  · rw [Slice.set_val_eq, List.drop_set_of_lt (by omega), ← List.drop_drop, h3, List.drop_drop]

@[step] theorem copy_bytes_spec (a : Slice U8) (i : Usize) (b : Slice U8) (j n : Usize) (ha : i.val + n.val ≤ a.val.length)
    (hb : j.val + n.val ≤ b.val.length) :
    encode.copy a i b j n ⦃ r => Written r.val b.val j.val (part (bytes a.val) i.val n.val) ⦄ := by
  unfold encode.copy encode.copy_loop
  refine spec_mono (write_loop (Vector.ofFn fun t : Fin n.val => byte a.val[i.val + t.val]!) ([·]) 1 j.val (fun _ => rfl)
    _ n rfl b (by omega) (fun t it it' s ht e hl => ?_) fun it it' s e => ?_) fun r hr => ?_
  · simp only [encode.copy_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [Vector.getElem_ofFn, ← i1_post, getElem!_pos _ _ (by omega), ← i2_post, one_mul, ← i3_post, s_post]
    exact written_set _ _ _ (by omega)
  · simp [encode.copy_loop.body, e]
  · convert hr using 1
    refine List.ext_getElem (by simp [part]; omega) fun t h1 h2 => ?_
    have : i.val + t < a.val.length := by simp [part] at h1; omega
    simp [part, bytes, List.flatMap_singleton', this]

end Refine.Mldsa
