import Refine.FrazilRobust.Proof.Letter.Read
/-! seal and join, and what is read back. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Classical
open Common (Bytes)

theorem le_low (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (by simp [Fin.ofNat])
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt this])
theorem three_bytes (x : Usize) : (le 4 (UScalar.cast .U32 x).val).take 3 = le 3 x.val := by
  rw [UScalar.cast_val_eq]
  exact (congrArg (List.take 3) (le_low 4 x.val)).trans (by simp [le, List.range_succ])
theorem put_length (out : alloc.vec.Vec U8) (x : Usize) (h : out.val.length + 3 ≤ Usize.max) :
    (do let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
          (core.num.U32.to_le_bytes (UScalar.cast .U32 x)) { «end» := 3#usize }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) ⦃ r => bytes r.val = bytes out.val ++ le 3 x.val ⦄ := by
  step as ⟨s, hs, hl⟩
  step as ⟨r, hr⟩
  rw [hr, bytes_append, hs, ← three_bytes, ← u32_to_le, ← bytes_take]
  simp [List.slice]

theorem joinUp_cons (x : Bytes) (l : List Bytes) : joinUp (x :: l) = (if l = [] then [] else le 3 x.length) ++ x ++ joinUp l := by
  cases l <;> simp [joinUp]
theorem sealUp_cons (x : Part) (l : List Part) :
    sealUp (x :: l) = le 1 (x.1 + if l = [] then 0 else 128) ++ (if l = [] then [] else le 3 x.2.length) ++ x.2 ++ sealUp l := by
  cases l <;> simp [sealUp]

theorem join_spec (W : Words64) (l : Slice (alloc.vec.Vec U8)) (h : (joinUp (owned l.val)).length < 2 ^ 60) :
    letter.join l ⦃ r => bytes r.val = joinUp (owned l.val) ⦄ := by
  have hm := size_max W
  unfold letter.join letter.join_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val ++ joinUp (owned (l.val.drop k)) = joinUp (owned l.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < l.val.length := by simpa using hi
    rw [List.drop_eq_getElem_cons hi, owned, List.map_cons, joinUp_cons, ← owned] at ho
    have hl := congrArg List.length ho
    simp only [letter.join_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨j, hj⟩
    have hn : owned (l.val.drop (i.val + 1)) = [] ↔ ¬ j < l.len := by simp [owned]; scalar_tac
    refine spec_bind (Pₘ := fun r => bytes r.val = bytes o.val ++ if j < l.len then le 3 l.val[i.val].val.length else []) ?_ fun w hw => ?_
    · split
      · step as ⟨v, hv⟩
        rw [if_neg (by simpa [hn])] at hl
        exact spec_mono (put_length o _ (by simp at hl; omega)) fun r hr => by simpa [hv] using hr
      · simp
    · have lw := congrArg List.length hw
      simp only [hn, ite_not] at ho hl
      step as ⟨v, hv⟩
      step as ⟨r, hr⟩
      · simp only [List.length_append, bytes_length, deref_val, hv] at hl lw ⊢; omega
      exact ⟨_, rfl, by rw [hr, ← ho, bytes_append, hw, deref_val, hv]; simp⟩
  · intro it it' o e ho
    simpa [letter.join_loop.body, e, owned, joinUp] using ho

theorem seal_spec (W : Words64) (l : Slice (U8 × alloc.vec.Vec U8)) (hk : ∀ x ∈ l.val, x.1.val < 128) (h : (sealUp (partsIn l.val)).length < 2 ^ 60) :
    letter.seal l ⦃ r => bytes r.val = sealUp (partsIn l.val) ⦄ := by
  have hm := size_max W
  unfold letter.seal letter.seal_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val ++ sealUp (partsIn (l.val.drop k)) = sealUp (partsIn l.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < l.val.length := by simpa using hi
    rw [List.drop_eq_getElem_cons hi, partsIn, List.map_cons, sealUp_cons, ← partsIn] at ho
    have hl := congrArg List.length ho
    have hk := hk _ (List.getElem_mem hi)
    obtain ⟨x, ex, hx⟩ := spec_imp_exists (Slice.index_usize_spec l i hi)
    rw [← hx] at ho hl hk
    obtain ⟨k, v⟩ := x
    simp only [letter.seal_loop.body, e, ex, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨j, hj⟩
    have hn : partsIn (l.val.drop (i.val + 1)) = [] ↔ ¬ j < l.len := by simp [partsIn]; scalar_tac
    simp only [hn, ite_not, List.length_append, bytes_length, le_length] at ho hl hk
    have hb : (UScalar.cast_fromBool .U8 (decide (j < l.len))).val = if j < l.len then 1 else 0 := by by_cases c : j < l.len <;> simp [c]
    step as ⟨t, ht⟩
    have hor : (k ||| t).val = k.val + if j < l.len then 128 else 0 := by
      rw [Scalar.or_high (k := 7) (v := if j < l.len then 1 else 0) hk (by rw [ht, hb]; split <;> simp [U8.size, U8.numBits])]
      split <;> rfl
    step as ⟨u, hu⟩
    have lu : u.val.length = o.val.length + 1 := by simp [hu]
    refine spec_bind (Pₘ := fun r => bytes r.val = bytes u.val ++ if j < l.len then le 3 v.val.length else []) ?_ fun w hw => ?_
    · split
      · rename_i c
        rw [if_pos c] at hl
        exact spec_mono (put_length u _ (by simp at hl; omega)) fun r hr => by simpa using hr
      · simp
    · have lw := congrArg List.length hw
      step as ⟨r, hr⟩
      · simp only [List.length_append, bytes_length, deref_val] at lw ⊢; omega
      exact ⟨_, rfl, by rw [hr, ← ho, bytes_append, hw, deref_val, hu, ← hor, le_one]; simp⟩
  · intro it it' o e ho
    simpa [letter.seal_loop.body, e, partsIn, sealUp] using ho

theorem nextPart_le (x y : Bytes) (h : x.length < 2 ^ 24) : nextPart (le 3 x.length ++ x ++ y) = some (x, y) := by
  have e : number ((le 3 x.length ++ x ++ y).take 3) = x.length := by
    rw [List.append_assoc, List.take_left' (le_length _ _), number_le, Nat.mod_eq_of_lt (by omega)]
  rw [nextPart, e, if_pos (by simp), List.drop_left' (i := 3 + x.length) (by simp), List.append_assoc, List.drop_left' (le_length _ _), List.take_left' rfl]
theorem split_join : ∀ l : List Bytes, (∀ x ∈ l.dropLast, x.length < 2 ^ 24) → splitUp l.length (joinUp l) = some l
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, h => by
    have := split_join (y :: l) fun a ha => h a (by simp [ha])
    rw [joinUp, List.length_cons, List.length_cons, splitUp, nextPart_le _ _ (h x (by simp)), Option.bind_some, ← List.length_cons, this]
    · rfl
    · simp
theorem parts_seal : ∀ (l : List Part) (n : ℕ), l ≠ [] → l.length ≤ n → (∀ x ∈ l, x.1 < 128) → (∀ x ∈ l.dropLast, x.2.length < 2 ^ 24) →
    partsOf n (sealUp l) = some l
  | [], _, h, _, _, _ => absurd rfl h
  | _ :: _, 0, _, h, _, _ => by simp at h
  | [x], n + 1, _, _, h, _ => by
    have := h x (by simp)
    simp [sealUp, le, partsOf, Fin.ofNat, Nat.mod_eq_of_lt (show x.1 < 256 by omega), this]
  | x :: y :: l, n + 1, _, h, hk, hl => by
    have := parts_seal (y :: l) n (by simp) (by simpa using h) (fun a ha => hk a (by simp [ha])) fun a ha => hl a (by simp [ha])
    have k := hk x (by simp)
    have e : (Fin.ofNat 256 (x.1 + 128)).val = x.1 + 128 := Nat.mod_eq_of_lt (by omega)
    rw [sealUp, le_succ, show le 0 _ = [] from rfl, List.append_assoc, List.append_assoc, List.singleton_append, ← List.append_assoc, partsOf, e,
      if_neg (by omega), nextPart_le _ _ (hl x (by simp)), Option.bind_some, this]
    · simp
    · simp

end Refine.FrazilRobust.Proof
