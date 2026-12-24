import Refine.GlazeJoined.Proof.Cap.Sponge
import Refine.GlazeProof.Statement.Base
/-! # Words as bytes of cSHAKE256 -/
noncomputable section
namespace Refine.GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Sponge

def wordsB (w : List Lane) : Bytes := w.flatMap fun x => le 8 x.toNat
theorem wordsB_length (w : List Lane) : (wordsB w).length = 8 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [wordsB, List.flatMap_cons, List.length_append, le_length, List.length_cons] at *; omega
theorem le_bit (u : Lane) (j : ℕ) (hj : j < 64) : u.getLsbD j = ((le 8 u.toNat).getD (j / 8) 0).val.testBit (j % 8) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [le, List.getElem_map, List.getElem_range, Fin.val_ofNat]
  rw [show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat,
    show j % 8 + 8 * (j / 8) = j by omega]
  simp [show j % 8 < 8 by omega]
/-- The state and the place after the bytes M. -/
def Sits (s : State × ℕ) (M : Bytes) : Prop := s.1 = taken 136 24 M ∧ M.length % 136 = 8 * s.2
theorem Sits.feed {s M} (h : Sits s M) (w : Lane) : Sits (feed s w) (M ++ le 8 w.toNat) := by
  obtain ⟨A, p⟩ := s
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have e : xorAt (taken 136 24 M) (M.length % 136) (le 8 w.toNat) = A.setIfInBounds p (lane A p ^^^ w) := by
    rw [xorAt_word _ _ _ (by simp) (by omega) w (le_bit w), h2, ← h1, show 8 * p / 8 = p by omega]
  unfold Tree.feed
  split
  · exact ⟨by rw [taken_run_end (by omega) _ _ _ (by simp; omega), e], by simp; omega⟩
  · exact ⟨by rw [taken_run (by omega) _ _ _ (by simp; omega), e], by simp; omega⟩
theorem Sits.fold {s M} (h : Sits s M) (w : List Lane) : Sits (w.foldl Tree.feed s) (M ++ wordsB w) := by
  induction w generalizing s M with
  | nil => simpa [wordsB] using h
  | cons a w ih => simpa [wordsB, List.append_assoc] using ih (h.feed a)
/-- The first n words of the closed state are the first 8 n bytes of the stream. -/
theorem Sits.read {s M} (h : Sits s M) (n : ℕ) (hn : n ≤ 8) :
    wordsB ((List.range n).map (lane (close s))) = read (spongeP 136 24 4 M) 0 (8 * n) := by
  have e : close s = absorbP 136 24 (pad 136 4 M) := by
    rw [absorbP_pad (by omega) _ _ (by decide), close, h.1, h.2]
  rw [e]
  generalize hZ : absorbP 136 24 (pad 136 4 M) = Z
  have r : ∀ i < 64, spongeP 136 24 4 M i = readByte Z i := fun i hi => by
    rw [spongeP, hZ, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, wordsB, List.flatMap_append, ← wordsB, ih (by omega)]
    refine List.ext_getElem (by simp [Mldsa.read]) fun i h1 h2 => ?_
    have h3 : i < 8 * (n + 1) := by simpa only [Mldsa.read, List.length_ofFn] using h2
    by_cases c : i < 8 * n
    · rw [List.getElem_append_left (by simpa [Mldsa.read] using c)]; simp only [Mldsa.read, List.getElem_ofFn]
    · rw [List.getElem_append_right (by simpa [Mldsa.read] using c)]
      simp only [Mldsa.read, List.length_ofFn, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, le,
        List.getElem_map, List.getElem_range, List.getElem_ofFn, Nat.zero_add]
      rw [r i (by omega), readByte, show i / 8 = n by omega, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_mul,
        show i % 8 = i - 8 * n by omega]
      rfl

theorem add_bytes_spec (a : Std.Array U64 25#usize) (b : Slice U8) (h : b.length ≤ 200) :
    tree.add_bytes a b ⦃ r => st r = xorAt (st a) 0 (bytes b.val) ⦄ := by
  unfold tree.add_bytes tree.add_bytes_loop
  refine index_loop _ (fun k r => st r = xorAt (st a) 0 ((bytes b.val).take k)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e hr
    have hi' : i.val < b.length := by simpa using hi
    simp only [tree.add_bytes_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨y, _, hy⟩
    step as ⟨i6, h6⟩
    step with get_W r i6 (by simp; omega) as ⟨u, hu⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi'), xorAt_snoc, ← hr, hr', st_set, xorByte, List.length_take_of_le (by simpa using hi'.le),
      Nat.zero_add, ← h6, lane_st _ _ (by omega)]
    congr 1
    show u.bv ^^^ y.bv = _
    rw [hu, show U64.bv y = _ from hy, h4, h3, hx]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [bytes]
  · intro it it' r e hr
    simp only [tree.add_bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, by rw [hr, List.take_of_length_le (by simp)]⟩

theorem head_length (S : Bytes) (h : 0 < S.length ∧ S.length < 32) : cshakeHead [] S =
    ([1, 136, 1, 0, 1, Fin.ofNat 256 (8 * S.length)] ++ S) ++ .replicate ((136 - (6 + S.length) % 136) % 136) 0 := by
  have e : leftEncode (8 * S.length) = [1, Fin.ofNat 256 (8 * S.length)] := by
    rw [Encode.leftEncode_eq (n := 1) ⟨le_rfl, by omega, .inl rfl⟩]; simp; rfl
  simp only [cshakeHead, bytepad, encodeString, e, show leftEncode 136 = [1, 136] by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel, List.length_nil,
    show leftEncode (8 * 0) = [1, 0] by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel]
  simp; congr 2; omega
theorem labelled_spec (l : Slice U8) (h : 0 < l.length ∧ l.length < 32) :
    tree.labelled l ⦃ r => Sits (st r, 0) (cshakeHead [] (bytes l.val)) ⦄ := by
  unfold tree.labelled
  replace h : 0 < l.val.length ∧ l.val.length < 32 := h
  simp only [lift, bind_tc_ok]
  have c : (UScalar.cast .U8 (Slice.len l)).val = l.val.length := by simp [UScalar.cast_val_eq]; omega
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  · simp [alloc.slice.Slice.into_vec]; scalar_tac
  have hb : bytes v.val = [1, 136, 1, 0, 1, Fin.ofNat 256 (8 * (bytes l.val).length)] ++ bytes l.val := by
    rw [hv, bytes_append]
    congr 1
    simp only [alloc.slice.Slice.into_vec, Array.to_slice, Array.make, bytes, List.map_cons, List.map_nil, List.length_map]
    refine congrArg (fun x => [1, 136, 1, 0, 1, x]) (Fin.ext ?_)
    rw [byte_val, hi, c, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl : v.val.length = 6 + l.val.length := by have := congrArg List.length hb; simp at this; omega
  step with add_bytes_spec _ v.deref (by simp; omega) as ⟨s, hs⟩
  refine spec_mono (keccak_p_run s 24#usize (by simp)) fun r hr => ⟨?_, Encode.bytepad_length _⟩
  have n : ([1, 136, 1, 0, 1, Fin.ofNat 256 (8 * (bytes l.val).length)] ++ bytes l.val).length = 6 + (bytes l.val).length := by simp; omega
  show st r = _
  rw [head_length _ (by simpa using h), ← n, taken_zeros (by omega), if_neg (by rw [n]; simp; omega), hr, hs, deref_val, hb, st_zero,
    ← List.nil_append (_ ++ bytes l.val), taken_run (by omega) _ _ _ (by rw [n]; simp; omega), taken_nil]
  rfl

end Refine.GlazeJoined.Tree
