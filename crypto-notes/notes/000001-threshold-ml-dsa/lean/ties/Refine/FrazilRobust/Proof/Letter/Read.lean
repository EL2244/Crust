import Refine.FrazilRobust.Proof.Letter.Reader
/-! split and open. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Classical
open frazil_robust.letter (Reader)
open Common (Bytes)

theorem part_last (r : Reader) (b : Slice U8) (h : r.val ≤ b.val.length) :
    ∃ v r', Reader.part r b false = ok (.Ok v, r') ∧ bytes v.val = (bytes b.val).drop r.val ∧ r'.val = b.val.length := by
  obtain ⟨i, e, hi⟩ := spec_imp_exists (Usize.sub_spec (x := b.len) (y := r) (by scalar_tac))
  have hi : i.val = b.val.length - r.val := by scalar_tac
  obtain ⟨y, r', e', hy, hr⟩ := take_ok r b i (by omega)
  refine ⟨⟨y⟩, r', by simp [Reader.part, e, e', to_vec_eq], ?_, by omega⟩
  rw [vec_mk_val, hy, List.take_of_length_le (by simp; omega), bytes_drop]
theorem part_none (W : Words64) (r : Reader) (b : Slice U8) (n : nextPart ((bytes b.val).drop r.val) = none) :
    ∃ r', Reader.part r b true = ok (.Err .Malformed, r') := by
  by_cases c : r.val + 3 ≤ b.val.length
  · obtain ⟨y, r', e, hy, hr⟩ := number_ok W r b 3#usize c (by simp)
    have : b.val.length < r'.val + y.val := by
      by_contra k
      rw [nextPart, if_pos (by simp at hy hr ⊢; omega)] at n
      cases n
    exact ⟨r', by simp [Reader.part, e, take_err r' b y this]⟩
  · exact ⟨r, by simp [Reader.part, number_err r b 3#usize (by simpa using c)]⟩
theorem part_some (W : Words64) (r : Reader) (b : Slice U8) (h : r.val ≤ b.val.length) {x} (n : nextPart ((bytes b.val).drop r.val) = some x) :
    ∃ v r', Reader.part r b true = ok (.Ok v, r') ∧ bytes v.val = x.1 ∧ r'.val ≤ b.val.length ∧ (bytes b.val).drop r'.val = x.2 := by
  rw [nextPart] at n
  split at n
  · rename_i c
    rw [List.length_drop, bytes_length] at c
    obtain ⟨y, r', e, hy, hr⟩ := number_ok W r b 3#usize (by simp; omega) (by simp)
    simp only [UScalar.ofNatCore_val_eq] at hy hr
    obtain ⟨z, r2, e', hz, hr2⟩ := take_ok r' b y (by omega)
    cases n
    refine ⟨⟨z⟩, r2, by simp [Reader.part, e, e', to_vec_eq], ?_, by omega, ?_⟩
    · rw [vec_mk_val, hz, bytes_take, bytes_drop, hr, hy, List.drop_drop]
    · rw [hr2, hr, hy, Nat.add_assoc]; simp only [List.drop_drop]
  · cases n

theorem split_spec (W : Words64) (b : Slice U8) (n : Usize) :
    letter.split b n ⦃ r => Matches (owned ·.val = ·) r (orElse .Malformed (splitUp n.val (bytes b.val))) ⦄ := by
  unfold letter.split letter.split_loop
  let I (k : ℕ) (x : Reader × alloc.vec.Vec (alloc.vec.Vec U8) × Bool) : Prop := x.2.1.val.length ≤ k ∧ if x.2.2 = true then x.1.val ≤ b.val.length ∧
    splitUp n.val (bytes b.val) = (splitUp (n.val - k) ((bytes b.val).drop x.1.val)).map (owned x.2.1.val ++ ·) else splitUp n.val (bytes b.val) = none
  refine spec_bind (index_loop _ I (I n.val) _ _ _ (by simp) (by simp [I, owned]) ?_ ?_) ?_
  · rintro i it it' ⟨r, out, good⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [letter.split_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    cases good
    · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, h2⟩
    · obtain ⟨h2, h3⟩ := h2
      simp only [if_true]
      step as ⟨j, hj⟩
      have hp := fun v => spec_imp_exists (alloc.vec.Vec.push_spec out v (by scalar_tac))
      by_cases c : i.val + 1 < n.val
      · obtain ⟨m, hm⟩ : ∃ m, n.val - i.val = m + 2 := ⟨n.val - i.val - 2, by omega⟩
        rw [decide_eq_true (show j < n by scalar_tac)]
        rw [hm, splitUp] at h3
        cases hn : nextPart ((bytes b.val).drop r.val) with
        | none =>
          obtain ⟨r', e'⟩ := part_none W r b hn
          simp only [e', bind_tc_ok, uncurry_apply_pair, spec_ok]
          exact ⟨_, rfl, by dsimp only; omega, by simpa [hn] using h3⟩
        | some x =>
          obtain ⟨v, r', e', h4, h5, h6⟩ := part_some W r b h2 hn
          obtain ⟨w, ew, hw⟩ := hp v
          simp only [e', ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
          refine ⟨_, rfl, by simp [hw]; omega, h5, ?_⟩
          dsimp only
          rw [h3, hn, h6, show n.val - (i.val + 1) = m + 1 by omega, hw]
          simp [owned, h4, Function.comp_def]
      · rw [decide_eq_false (show ¬ j < n by scalar_tac)]
        obtain ⟨v, r', e', h4, h5⟩ := part_last r b h2
        obtain ⟨w, ew, hw⟩ := hp v
        simp only [e', ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
        refine ⟨_, rfl, by simp [hw]; omega, h5.le, ?_⟩
        dsimp only
        rw [h3, show n.val - i.val = 1 by omega, show n.val - (i.val + 1) = 0 by omega, hw, h5]
        simp [owned, h4, splitUp]
  · rintro it it' ⟨r, out, good⟩ e h
    simp only [letter.split_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  · rintro ⟨r, out, good⟩ ⟨-, h⟩
    cases good
    · simp only [Bool.false_eq_true, if_false] at h
      simp [h, Matches, orElse]
    · obtain ⟨h2, h3⟩ := h
      simp only [Nat.sub_self, splitUp, List.drop_eq_nil_iff, bytes_length] at h2 h3
      by_cases c : r.val = b.val.length
      · simp only [uncurry_apply_pair, if_true]
        rw [if_pos (by scalar_tac), h3, if_pos c.ge]; simp [Matches, orElse]
      · simp only [uncurry_apply_pair, if_true]
        rw [if_neg (by scalar_tac), h3, if_neg (by omega)]; simp [Matches, orElse]

theorem answered_eq (k : U8) : letter.answered k = ok (decide (Answered k.val)) := by
  unfold letter.answered Answered
  split <;> simp_all [UScalar.eq_equiv]
  all_goals first | decide | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption)

theorem top_bit (k : U8) : ∃ i : U8, k >>> 7#i32 = ok i ∧ (i = 1#u8 ↔ 128 ≤ k.val) := by
  have : k >>> 7#i32 ⦃ i => (i = 1#u8 ↔ 128 ≤ k.val) ⦄ := by
    step as ⟨i, hi⟩
    have := k.hBounds
    simp only [UScalar.eq_equiv, hi, Nat.shiftRight_eq_div_pow] at *
    scalar_tac
  exact spec_imp_exists this
/-- What next gives on the bytes that are left: the first byte, the body and the bytes after it. -/
def nextIn : Bytes → Option (ℕ × Bytes × Bytes)
  | [] => none
  | k :: b => if k.val < 128 then some (k.val, b, []) else (nextPart b).map (k.val, ·)
theorem next_spec (W : Words64) (r : Reader) (b : Slice U8) (h : r.val ≤ b.val.length) :
    letter.next b r ⦃ x r' => match nextIn ((bytes b.val).drop r.val) with
      | none => x = .Err .Malformed
      | some y => ∃ k v, x = .Ok (k, v) ∧ k.val = y.1 ∧ bytes v.val = y.2.1 ∧ r.val < r'.val ∧ r'.val ≤ b.val.length ∧
        (bytes b.val).drop r'.val = y.2.2 ⦄ := by
  by_cases c : r.val < b.val.length
  · obtain ⟨y, r', e, hy, hr⟩ := number_ok W r b 1#usize c (by simp)
    have hd := List.drop_eq_getElem_cons (l := bytes b.val) (i := r.val) (by simpa using c)
    generalize (bytes b.val)[r.val]'(by simpa using c) = k at hd
    simp only [UScalar.ofNatCore_val_eq] at hy hr
    have hk : (UScalar.cast .U8 y).val = k.val := by
      rw [UScalar.cast_val_eq, hy, hd]; simp [number, Nat.mod_eq_of_lt k.isLt]
    obtain ⟨i, ei, hi⟩ := top_bit (UScalar.cast .U8 y)
    rw [hd, ← hr, nextIn]
    simp only [letter.next, e, bind_tc_ok, uncurry_apply_pair, branch_ok, lift, ei]
    by_cases m : k.val < 128
    · obtain ⟨v, r2, e2, h1, h2⟩ := part_last r' b (by omega)
      rw [decide_eq_false (by rw [hi]; omega), if_pos m]
      simp only [e2, bind_tc_ok, uncurry_apply_pair, branch_ok, spec_ok]
      exact ⟨_, _, rfl, hk, h1, by omega, h2.le, by simp [h2]⟩
    · rw [decide_eq_true (by rw [hi]; omega), if_neg m]
      cases hn : nextPart ((bytes b.val).drop r'.val) with
      | none =>
        obtain ⟨r2, e2⟩ := part_none W r' b hn
        simp [e2]
      | some x =>
        obtain ⟨v, r2, e2, h1, h2, h3⟩ := part_some W r' b (by omega) hn
        simp only [e2, bind_tc_ok, uncurry_apply_pair, branch_ok, spec_ok, Option.map_some]
        refine ⟨_, _, rfl, hk, h1, ?_, h2, h3⟩
        have l := congrArg List.length h3
        rw [nextPart] at hn
        split at hn <;> cases hn
        simp at l; omega
  · rw [List.drop_of_length_le (by simpa using c)]
    simp [letter.next, number_err r b 1#usize (by simp; omega), nextIn]
theorem partsOf_succ (n : ℕ) (b : Bytes) : partsOf (n + 1) b = (nextIn b).bind fun y =>
    if y.1 < 128 then some [(y.1, y.2.1)] else (partsOf n y.2.2).map ((y.1 - 128, y.2.1) :: ·) := by
  rcases b with _ | ⟨k, b⟩
  · rfl
  · rw [partsOf, nextIn]
    split_ifs with c
    · simp [c]
    · cases nextPart b <;> simp [c]
theorem nextIn_lt {b y} (h : nextIn b = some y) : y.1 < 256 := by
  rcases b with _ | ⟨k, b⟩
  · cases h
  · rw [nextIn] at h
    split_ifs at h
    · cases h; exact k.isLt
    · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact k.isLt

theorem open_spec (W : Words64) (b : Slice U8) :
    letter.open b ⦃ r => Matches (partsIn ·.val = ·) r (orElse .Malformed (openUp (bytes b.val))) ⦄ := by
  unfold letter.open letter.open_loop
  have hm := size_max W
  let post (x : alloc.vec.Vec (U8 × alloc.vec.Vec U8) × Bool) : Prop := openUp (bytes b.val) = if x.2 = true then some (partsIn x.1.val) else none
  refine spec_bind (Pₘ := post) ?_ ?_
  · refine loop.spec_decr_nat (fun x => if x.2.2.1 = true then b.val.length + 1 - x.1.val else 0)
      (fun x => if x.2.2.1 = true then x.1.val ≤ b.val.length ∧ x.2.1.val.length ≤ 256 ∧ x.2.2.2.1.val = (partsIn x.2.1.val).countP (Answered ·.1) ∧
        x.2.2.2.1.val ≤ 2 ∧ partsOf 256 (bytes b.val) = (partsOf (256 - x.2.1.val.length) ((bytes b.val).drop x.1.val)).map (partsIn x.2.1.val ++ ·)
        else post (x.2.1, x.2.2.2.2)) _ _ _ ?_ (by simp [partsIn])
    rintro ⟨r, out, more, asked, good⟩ h
    cases more
    · simpa [letter.open_loop.body] using h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      dsimp only at h1 h2 h3 h4 h5
      obtain ⟨⟨x, r'⟩, e, hx⟩ := spec_imp_exists (next_spec W r b h1)
      simp only [letter.open_loop.body, if_true, e, bind_tc_ok, uncurry_apply_pair, lift, answered_eq] at hx ⊢
      cases hn : nextIn ((bytes b.val).drop r.val) with
      | none =>
        rw [hn] at hx
        subst hx
        refine (spec_ok _).2 ⟨?_, by simp; omega⟩
        have : partsOf (256 - out.val.length) ((bytes b.val).drop r.val) = none := by
          rcases 256 - out.val.length with _ | n
          · simp [partsOf]
          · rw [partsOf_succ, hn]; rfl
        simp [post, openUp, h5, this]
      | some y =>
        rw [hn] at hx
        obtain ⟨k, v, rfl, k1, k2, k3, k4, k5⟩ := hx
        have hy := nextIn_lt hn
        have hk : (k &&& 127#u8).val = k.val % 128 := Scalar.and_low (k := 7) rfl
        obtain ⟨w, ew, hw⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out (k &&& 127#u8, v) (by scalar_tac))
        obtain ⟨i, ei, hi⟩ := top_bit k
        have hb : (UScalar.cast_fromBool .Usize (decide (Answered (k &&& 127#u8).val))).val = if Answered (k.val % 128) then 1 else 0 := by
          rw [hk]; by_cases a : Answered (k.val % 128) <;> simp [a]
        obtain ⟨a, ea, ha⟩ := spec_imp_exists (Usize.add_spec (x := asked) (y := UScalar.cast_fromBool .Usize (decide (Answered (k &&& 127#u8).val)))
          (by rw [hb]; split <;> omega))
        have hp : partsIn w.val = partsIn out.val ++ [(y.1 % 128, y.2.1)] := by simp [partsIn, hw, hk, k1, k2]
        have hc : a.val = (partsIn w.val).countP (Answered ·.1) := by
          rw [hp, List.countP_append, ha, hb, h3, k1]; by_cases a : Answered (y.1 % 128) <;> simp [a]
        have hl : w.val.length = out.val.length + 1 := by simp [hw]
        simp only [uncurry_apply_pair, ew, ea, bind_tc_ok, ei, letter.MOST_PARTS, letter.MOST_ANSWERED]
        by_cases c1 : w.val.length ≤ 256
        · obtain ⟨n, hn'⟩ : ∃ n, 256 - out.val.length = n + 1 := ⟨255 - out.val.length, by omega⟩
          rw [hn', partsOf_succ n, hn, Option.bind_some] at h5
          have h6 : partsOf 256 (bytes b.val) = if y.1 < 128 then some (partsIn w.val) else (partsOf n y.2.2).map (partsIn w.val ++ ·) := by
            rw [h5, hp]
            split_ifs with c
            · simp [Nat.mod_eq_of_lt c]
            · simp [show y.1 % 128 = y.1 - 128 by omega, Function.comp_def]
          rw [if_pos (by scalar_tac)]
          by_cases c2 : a.val ≤ 2
          · simp only [bind_tc_ok, show a ≤ 2#usize by scalar_tac, decide_true, if_true, spec_ok]
            by_cases c3 : y.1 < 128
            · rw [decide_eq_false (by rw [hi]; omega)]
              refine ⟨?_, by simp; omega⟩
              simp [post, openUp, h6, c3, ← hc, c2]
            · rw [decide_eq_true (by rw [hi]; omega)]
              refine ⟨?_, by simp; omega⟩
              simp only [if_true]
              exact ⟨k4, c1, hc, c2, by rw [h6, if_neg c3, k5, show 256 - w.val.length = n by omega]⟩
          · simp only [bind_tc_ok, show ¬ a ≤ 2#usize by scalar_tac, decide_false, Bool.false_eq_true, if_false, spec_ok]
            refine ⟨?_, by simp; omega⟩
            simp only [post, openUp, h6, Bool.false_eq_true, if_false, Option.filter_eq_none_iff]
            intro l hl
            split_ifs at hl
            · cases hl; simp [← hc, c2]
            · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 hl
              simp [List.countP_append, ← hc]; omega
        · rw [if_neg (by scalar_tac)]
          simp only [bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
          refine ⟨?_, by simp; omega⟩
          simp [post, openUp, h5, show 256 - out.val.length = 0 by omega, partsOf]
  · rintro ⟨out, good⟩ h
    cases good <;> simp_all [post, Matches, orElse]

end Refine.FrazilRobust.Proof
