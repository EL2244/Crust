import Refine.Digest.Proof.Scalar

/-! # Draws of six bytes -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest

theorem number_take (l : List U8) (k n : ℕ) (h : n + k ≤ l.length) :
    number ((l.drop n).take k) = ∑ b ∈ range k, l[n + b]!.val * 256 ^ b := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, number, List.foldr_cons, ← number,
      ih _ (by omega), sum_range_succ', mul_sum, add_comm, getElem!_pos l (n + 0) (by omega)]
    congr 1
    · exact sum_congr rfl fun b _ => by rw [show n + 1 + b = n + (b + 1) by omega]; ring
    · simp

theorem bytes_lt (f : ℕ → U8) (k : ℕ) : ∑ b ∈ range k, (f b).val * 256 ^ b < 256 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (f k).val * 256 ^ k ≤ 255 * 256 ^ k := Nat.mul_le_mul_right _ (by scalar_tac)
    rw [sum_range_succ, pow_succ]; omega

abbrev Bytes57936 := Array U8 57936#usize
/-- Draw i of a stream, as a number. -/
def drawAt (x : Bytes57936) (i : ℕ) : ℕ := ∑ b ∈ range 6, x.val[6 * i + b]!.val * 256 ^ b
theorem drawAt_lt (x : Bytes57936) (i : ℕ) : drawAt x i < 2 ^ 48 := bytes_lt (fun b => x.val[6 * i + b]!) 6

theorem draws_val (x : Bytes57936) (i : Fin 9656) : (draws x i).val = drawAt x i := by
  have hl : x.val.length = 57936 := x.property
  have := i.isLt
  rw [draws, Fin.val_ofNat, number_take _ _ _ (by omega)]
  exact Nat.mod_eq_of_lt (drawAt_lt x i)

@[step] theorem draw_spec (x : Bytes57936) (i : Usize) (hi : i.val < 9656) :
    matrix.draw x i ⦃ d => d.val = drawAt x i.val ⦄ := by
  refine Rust.index_loop _ (fun k (d : U64) => d.val = ∑ b ∈ range k, x.val[6 * i.val + b]!.val * 256 ^ b) _ _ _ _
    (by simp) rfl (fun b it it' d hb e h => ?_) fun it it' d e h => ?_
  · simp only [matrix.draw_loop.body, e, bind_tc_ok]
    have hb' : b.val < 6 := hb
    have lt := bytes_lt (fun b => x.val[6 * i.val + b]!) (b.val + 1)
    have top : 256 ^ (b.val + 1) ≤ 256 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [sum_range_succ, ← h] at lt
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with read_spec as ⟨y, ey⟩
    step as ⟨z, ez⟩
    have vz : z.val = y.val := by rw [ez]; simp
    step as ⟨i5, e5⟩
    step as ⟨s, es⟩
    have vs : s.val = x.val[6 * i.val + b.val]!.val * 256 ^ b.val := by
      rw [es, Nat.shiftLeft_eq, vz, ey, e2, e1, e5, pow_mul, show 2 ^ 8 = 256 from rfl]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
    step as ⟨d1, ed⟩
    exact ⟨d1, rfl, by rw [ed, sum_range_succ, h, vs]⟩
  · simp only [matrix.draw_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨d, rfl, h⟩

@[step] theorem put_spec (x : Bytes57936) (i : Usize) (d : U64) (hi : i.val < 9656) (hd : d.val < 2 ^ 48) :
    matrix.put x i d ⦃ y => drawAt y i.val = d.val ∧ ∀ j, j ≠ i.val → drawAt y j = drawAt x j ⦄ := by
  refine Rust.index_loop _ (fun k (y : Bytes57936) => ∀ j, y.val[j]!.val =
      if 6 * i.val ≤ j ∧ j < 6 * i.val + k then d.val / 256 ^ (j - 6 * i.val) % 256 else x.val[j]!.val) _ _ _ _
    (by simp) (fun j => (if_neg (by simp)).symm) (fun b it it' y hb e h => ?_) fun it it' y e h => ?_
  · simp only [matrix.put_loop.body, e, bind_tc_ok]
    have hb' : b.val < 6 := hb
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨v, ev⟩
    step as ⟨a, ea⟩
    refine ⟨a, rfl, fun j => ?_⟩
    rw [ea, set_get y i4 v j (by scalar_tac)]
    split_ifs with c c' c'
    · rw [ev, UScalar.cast_val_eq, e2, Nat.shiftRight_eq_div_pow, e1, pow_mul, show j - 6 * i.val = b.val by omega]
      rfl
    · omega
    · rw [h, if_pos (by omega)]
    · rw [h, if_neg (by omega)]
  · simp only [matrix.put_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨y, rfl, ?_, fun j hj => sum_congr rfl fun b hb => ?_⟩
    · have byte (b : ℕ) (hb : b < 6) : y.val[6 * i.val + b]!.val = d.val / 256 ^ b % 256 := by
        rw [h, if_pos ⟨by omega, by simpa using hb⟩, Nat.add_sub_cancel_left]
      rw [drawAt, sum_congr rfl fun b hb => by rw [byte b (mem_range.1 hb)]]
      simp only [sum_range_succ, range_zero, sum_empty]
      omega
    · have := mem_range.1 hb
      rw [h, if_neg (by simp only [UScalar.ofNatCore_val_eq]; omega)]

end Refine.Digest
