import NistP.Small.Aeneas.Numbers
/-! # The parameters of the curves -/
namespace NistP.Small.Aeneas.Param
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

def value : List ℕ → ℕ := List.foldr (· + 2 ^ 64 * ·) 0
theorem num_eq (l : List U64) : num l = value (nl l) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [num, wl, nl, value, List.map_cons, number, List.foldr_cons] at ih ⊢; rw [ih]; rfl

def nine (v : ℕ) : List ℕ := (List.range 9).map fun i => v / 2 ^ (64 * i) % 2 ^ 64
theorem digits_value : ∀ l : List U64, nl l = (List.range l.length).map fun i => num l / 2 ^ (64 * i) % 2 ^ 64
  | [] => rfl
  | a :: l => by
    have h : a.val < 2 ^ 64 := by scalar_tac
    have e : num (a :: l) = a.val + 2 ^ 64 * num l := rfl
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, e, show nl (a :: l) = a.val :: nl l from rfl, digits_value l]
    congr 1
    · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]; omega
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one]
      rw [Nat.add_comm (64 * i), Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, Nat.zero_add]
theorem nl_nine (x : Nine) : nl x.val = nine (num x.val) := by rw [digits_value, x.property]; rfl

/-- The words after i digits from the end of s. -/
def hexed (s : List ℕ) : ℕ → List ℕ
  | 0 => .replicate 9 0
  | i + 1 => let w := hexed s i; let x := s.getD (s.length - 1 - i) 0
    w.set (i / 16) (w.getD (i / 16) 0 ||| ((x &&& 15) + x >>> 6 * 9) <<< (i % 16 * 4) % 2 ^ 64)

theorem hex_spec (s : Slice U8) (h : s.length ≤ 144) : curve.hex s ⦃ r => num r.val = value (hexed (s.val.map (·.val)) s.length) ⦄ := by
  unfold curve.hex curve.hex_loop
  apply loop.spec_decr_nat (fun x => s.length - x.2.val) (fun x => x.2.val ≤ s.length ∧ nl x.1.val = hexed (s.val.map (·.val)) x.2.val)
  · rintro ⟨w, i⟩ ⟨hi, hw⟩
    unfold curve.hex_loop.body
    simp only at hi hw ⊢
    split
    · step*
      have lt : i.val < s.length := by scalar_tac
      have l9 : i.val / 16 < w.val.length := by simp; omega
      refine ⟨by omega, ?_, by omega⟩
      have e6 : i6.val = x.val &&& 15 := by simp [i6_post, i5_post]
      have e8 : i8.val = x.val >>> 6 := by simp [i8_post, i7_post]
      have ex : (s.val.map (·.val)).getD ((s.val.map (·.val)).length - 1 - i.val) 0 = x.val := by
        have : i4.val = s.val.length - 1 - i.val := by scalar_tac
        rw [List.length_map, ← this, x_post]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i4.val < s.val.length by scalar_tac)]
      rw [i17_post, hexed, ← hw, ex, a_post]
      simp only [nl, Std.Array.set_val_eq, List.map_set, i14_post, i16_post, UScalar.val_or, i13_post, i10_post, i9_post, e6, e8, i12_post, i11_post, i15_post, U64.size, U64.numBits]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l9]
    · have : i.val = s.length := by scalar_tac
      simp only [spec_ok, num_eq, hw, this]
  · simp [hexed, nl]

theorem parameters_spec : curve.PARAMETERS ⦃ a => a.val.map (·.val.map (num ·.val)) =
    [[params384.p, params384.n, params384.b, params384.gx, params384.gy], [params521.p, params521.n, params521.b, params521.gx, params521.gy]] ⦄ := by
  unfold curve.PARAMETERS
  simp only [lift, bind_tc_ok]
  iterate 10 (apply spec_bind (hex_spec _ (by simp)); intro _ _)
  simp only [spec_ok, Std.Array.make_val, List.map_cons, List.map_nil, Std.Array.val_to_slice, Slice.length, *]
  decide +kernel

end NistP.Small.Aeneas.Param
