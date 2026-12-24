import Refine.Digest.Proof.Scalar
import Fips204.Proof.Forms

/-! # The stream of an address -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_digest Rust Result ControlFlow

/-- Byte i of the frame. -/
def frameAt (a : List U8) (j i : ℕ) : ℕ :=
  if i < 16 then matrix.LABEL.val[i]!.val else if i < 128 then 0 else if i < 132 then j / 256 ^ (i - 128) % 256
  else if i = 132 then 1 else if i < 136 then 0 else a[i - 136]!.val

theorem label_eq : bytes matrix.LABEL.val = "aggregate/matrix".toList.map fun c => .ofNat _ c.toNat := by
  unfold matrix.LABEL; decide

theorem getD_join {l m : Common.Bytes} {n : ℕ} (hl : l.length = n) (i : ℕ) :
    (l ++ m).getD i 0 = if i < n then l.getD i 0 else m.getD (i - n) 0 := by
  subst hl
  split_ifs with c
  · exact List.getD_append _ _ _ _ c
  · exact List.getD_append_right _ _ _ _ (by omega)

theorem ext_getD {l m : Common.Bytes} {n : ℕ} (hl : l.length = n) (hm : m.length = n)
    (h : ∀ i < n, (l.getD i 0).val = (m.getD i 0).val) : l = m :=
  List.ext_getElem (hl.trans hm.symm) fun i h1 h2 => Fin.ext (by
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, h i (hl ▸ h1)])

theorem getD_bytes (l : List U8) (i : ℕ) (h : i < l.length) : ((bytes l).getD i 0).val = l[i]!.val := by
  rw [getElem!_pos l i h, List.getD_eq_getElem _ _ (by simpa using h)]; simp [bytes]

theorem getD_integer (x k : ℕ) (h : k < 4) : ((Fips204.integerToBytes x 4).getD k 0).val = x / 256 ^ k % 256 := by
  interval_cases k <;> rfl

theorem five_parts (y L Z J O A : Common.Bytes) (hy : y.length = 144) (hL : L.length = 16) (hZ : Z.length = 112)
    (hJ : J.length = 4) (hO : O.length = 4) (hA : A.length = 8) (h : ∀ i < 144, (y.getD i 0).val =
      if i < 16 then (L.getD i 0).val else if i < 128 then (Z.getD (i - 16) 0).val else
      if i < 132 then (J.getD (i - 128) 0).val else if i < 136 then (O.getD (i - 132) 0).val else
      (A.getD (i - 136) 0).val) : y = L ++ Z ++ J ++ O ++ A := by
  refine ext_getD hy (by simp [*]) fun i hi => ?_
  rw [h i hi, getD_join (n := 136) (by simp [*]), getD_join (n := 132) (by simp [*]),
    getD_join (n := 128) (by simp [*]), getD_join hL]
  split_ifs <;> first | rfl | omega

theorem frame_ext (y a : List U8) (j : ℕ) (hy : y.length = 144) (ha : a.length = 8)
    (h : ∀ i < 144, y[i]!.val = frameAt a j i) : bytes y = frame (bytes a) j := by
  have hl : matrix.LABEL.val.length = 16 := matrix.LABEL.property
  have four : ∀ x, (Fips204.integerToBytes x 4).length = 4 := fun _ => by simp [Fips204.integerToBytes]
  unfold frame
  rw [← label_eq]
  refine five_parts _ _ _ _ _ _ (by rw [bytes_length, hy]) (by rw [bytes_length, hl]) List.length_replicate (four _)
    (four _) (by rw [bytes_length, ha]) fun i hi => ?_
  rw [getD_bytes _ _ (by omega), h i hi, frameAt]
  by_cases c1 : i < 16
  · rw [if_pos c1, if_pos c1, getD_bytes _ _ (by omega)]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : i < 128
  · rw [if_pos c2, if_pos c2, List.getD_replicate _ (by omega)]; rfl
  rw [if_neg c2, if_neg c2]
  by_cases c3 : i < 132
  · rw [if_pos c3, if_pos c3, getD_integer _ _ (by omega)]
  rw [if_neg c3, if_neg c3]
  by_cases c4 : i < 136
  · rw [if_pos c4, if_pos c4, getD_integer _ _ (by omega)]
    obtain rfl | rfl | rfl | rfl : i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 := by omega
    all_goals norm_num
  · rw [if_neg c4, if_neg c4, if_neg (by omega), getD_bytes _ _ (by omega)]

@[step] theorem frame_spec (a : Array U8 8#usize) (j : U32) :
    matrix.frame a j ⦃ y => bytes y.val = frame (bytes a.val) j.val ⦄ := by
  unfold matrix.frame
  have l0 : matrix.frame_loop0 ⟨0#usize, 16#usize⟩ (Array.repeat 144#usize 0#u8) ⦃ r =>
      (∀ i, 0 ≤ i → i < 16 → r.val[i]! = matrix.LABEL.val[i]!) ∧
        ∀ i, i < 0 ∨ 16 ≤ i → r.val[i]! = (Array.repeat 144#usize 0#u8).val[i]! ⦄ := by
    refine fill_loop _ (fun i v => v = matrix.LABEL.val[i]!) _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' x _ hi e _ _
      have : i.val < 16 := hi
      unfold matrix.frame_loop0.body; simp only [e, bind_tc_ok]
      step as ⟨v, ev⟩
      step as ⟨r, er⟩
      rw [er, ev, getElem!_pos]
    · intro it it' x e
      unfold matrix.frame_loop0.body; simp only [e, bind_tc_ok]; step*
  step with l0 as ⟨y1, h1, h1'⟩
  have l1 : matrix.frame_loop1 ⟨0#usize, 4#usize⟩ j y1 ⦃ r => ∀ i, r.val[i]!.val =
      if 128 ≤ i ∧ i < 132 then j.val / 256 ^ (i - 128) % 256 else y1.val[i]!.val ⦄ := by
    refine index_loop _ (fun k r => ∀ i, r.val[i]!.val =
      if 128 ≤ i ∧ i < 128 + k then j.val / 256 ^ (i - 128) % 256 else y1.val[i]!.val) _ _ _ _ (by simp)
      (fun i => by rw [if_neg (by simp)]) ?_ ?_
    · intro k it it' r hk e h
      have : k.val < 4 := hk
      unfold matrix.frame_loop1.body; simp only [e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨r', e5⟩
      refine ⟨_, rfl, fun i => ?_⟩
      rw [e5, set_get _ _ _ _ (by show i3.val < 144; omega)]
      by_cases c : i = i3.val
      · rw [if_pos c, if_pos (by omega), e4, UScalar.cast_val_eq, e2, e1, show i - 128 = k.val by omega,
          Nat.shiftRight_eq_div_pow, pow_mul]
        rfl
      · rw [if_neg c, h i]; exact if_congr (by omega) rfl rfl
    · intro it it' r e h
      unfold matrix.frame_loop1.body; simp only [e, bind_tc_ok]; step*
  step with l1 as ⟨y2, h2⟩
  step as ⟨y3, h3⟩
  have l2 : matrix.frame_loop2 ⟨0#usize, 8#usize⟩ a y3 ⦃ r => ∀ i, r.val[i]! =
      if 136 ≤ i ∧ i < 144 then a.val[i - 136]! else y3.val[i]! ⦄ := by
    refine index_loop _ (fun k r => ∀ i, r.val[i]! = if 136 ≤ i ∧ i < 136 + k then a.val[i - 136]! else y3.val[i]!)
      _ _ _ _ (by simp) (fun i => by rw [if_neg (by simp)]) ?_ ?_
    · intro k it it' r hk e h
      have : k.val < 8 := hk
      unfold matrix.frame_loop2.body; simp only [e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨r', e3⟩
      refine ⟨_, rfl, fun i => ?_⟩
      rw [e3, set_get _ _ _ _ (by show i2.val < 144; omega)]
      by_cases c : i = i2.val
      · rw [if_pos c, if_pos (by omega), e1, show i - 136 = k.val by omega, getElem!_pos]
      · rw [if_neg c, h i]; exact if_congr (by omega) rfl rfl
    · intro it it' r e h
      unfold matrix.frame_loop2.body; simp only [e, bind_tc_ok]; step*
  refine spec_mono l2 fun y hy => frame_ext _ _ _ y.property a.property fun i hi => ?_
  have zero : ∀ i < 144, (Array.repeat 144#usize 0#u8).val[i]!.val = 0 := fun i hi => by
    rw [Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi), List.getElem_replicate]; rfl
  have first : y1.val[i]!.val = if i < 16 then matrix.LABEL.val[i]!.val else 0 := by
    split_ifs with c
    · rw [h1 i (Nat.zero_le _) c]
    · rw [h1' i (.inr (by show 16 ≤ i; omega)), zero i hi]
  rw [hy i, h3, set_get _ _ _ _ (by simp), apply_ite UScalar.val, apply_ite UScalar.val, h2 i, first, frameAt]
  simp only [show (132#usize).val = 132 from rfl, show (1#u8).val = 1 from rfl]
  split_ifs <;> first | rfl | omega

theorem streams : Streams := by
  intro h X law a
  unfold matrix.stream
  have size : matrix.STREAM_BYTES.val = 57936 := by simp [matrix.STREAM_BYTES]
  generalize Array.repeat 57936#usize 0#u8 = x0
  generalize Array.repeat 64#usize 0#u8 = b0
  refine index_loop _ (fun k (s : Array U8 57936#usize × Array U8 64#usize) =>
    (∀ i < k, byte s.1.val[i]! = h (frame (bytes a.val) (i / 64)) (.ofNat _ i)) ∧
      (k % 64 ≠ 0 → s.2 = arr 64#usize (h (frame (bytes a.val) (k / 64))))) _ _ _ _ (Nat.zero_le _)
    ⟨fun _ c => absurd c (Nat.not_lt_zero _), fun c => absurd rfl c⟩ ?_ ?_
  · rintro i it it' ⟨x, b⟩ hi e ⟨h1, h2⟩
    rw [size] at hi
    unfold matrix.stream_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, e1⟩
    have block : (if i1 = 0#usize then (do
        let i2 ← i / 64#usize
        let i3 ← lift (UScalar.cast .U32 i2)
        let y ← matrix.frame a i3
        let s ← lift (Array.to_slice y)
        ext.sha512 s) else ok b) ⦃ r => r = arr 64#usize (h (frame (bytes a.val) (i.val / 64))) ⦄ := by
      split
      · step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step as ⟨y, ey⟩
        step as ⟨s, es⟩
        have : i3.val = i.val / 64 := by rw [e3, UScalar.cast_val_eq, e2]; exact Nat.mod_eq_of_lt (by simp; omega)
        rw [ext.sha512, law, es, Array.val_to_slice, ey, this]
        simp
      · simpa using h2 (by scalar_tac)
    step with block as ⟨b1, eb⟩
    step as ⟨i2, e2⟩
    step as ⟨v, ev⟩
    step as ⟨x1, ex⟩
    refine ⟨_, rfl, fun j hj => ?_, fun c => by rw [eb, show (i.val + 1) / 64 = i.val / 64 by omega]⟩
    dsimp only
    rw [ex, set_get _ _ _ _ hi]
    split_ifs with c
    · subst c
      simp [ev, eb, arr, unbytes, e2, Fin.ofNat]
      exact List.getElem_ofFn _
    · exact h1 j (by omega)
  · rintro it it' ⟨x, b⟩ e ⟨h1, -⟩
    unfold matrix.stream_loop.body
    simp only [e, bind_tc_ok]
    step*

end Refine.Digest
