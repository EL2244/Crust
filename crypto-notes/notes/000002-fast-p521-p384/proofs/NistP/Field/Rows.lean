import NistP.Field.RowDefs
import NistP.Field.Canon

/-!
# Rows and squares on full words
-/
namespace NistP.Limbs

theorem mac_zero (x y : Word) :
    (mac 0 x y 0).1.toNat + 2 ^ 64 * (mac 0 x y 0).2.toNat = x.toNat * y.toNat := by
  simpa using mac_spec 0 x y 0

theorem spread_spec (y : Word) : ∀ a : List Word,
    wval (spread y a) + 2 ^ 64 * wval (spread y a.tail) = wval a * y.toNat
  | [] => by simp [spread, wval]
  | [x] => by simpa [spread, wval] using mac_zero x y
  | [x, z] => by
    simp only [spread, wval, List.tail_cons]
    linear_combination mac_zero x y + 2 ^ 64 * mac_zero z y
  | x :: z :: w :: l => by
    have ih := spread_spec y (w :: l)
    simp only [spread, wval, List.tail_cons] at ih ⊢
    linear_combination mac_zero x y + 2 ^ 64 * mac_zero z y + 2 ^ 128 * ih

theorem length_spread (y : Word) : ∀ a : List Word, (spread y a).length = 2 * ((a.length + 1) / 2)
  | [] => rfl
  | [_] => by simp [spread]
  | _ :: _ :: l => by simp only [spread, List.length_cons, length_spread y l]; omega

theorem wval_append_zero (l : List Word) : wval (l ++ [0]) = wval l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, wval, ih]

/-- STATUS: A row `t + a y` on an even number of full words, by the products of the odd words and
then of the even words, is exact in one more word, and neither chain has a carry out. -/
theorem oddEvenRow_spec (y : Word) {t a : List Word} {k : ℕ} (hk : 0 < k) (ht : t.length = 2 * k)
    (ha : a.length = 2 * k) :
    (oddEvenRow y t a).1.length = 2 * k + 1 ∧
    wval (oddEvenRow y t a).1 = wval t + wval a * y.toNat ∧ (oddEvenRow y t a).2 = (false, false) := by
  obtain ⟨t0, tt, rfl⟩ : ∃ t0 tt, t = t0 :: tt := List.exists_cons_of_length_pos (by omega)
  have l1 : (tt ++ [0]).length = (spread y a.tail).length := by
    simp only [length_spread, List.length_append, List.length_tail, List.length_cons,
      List.length_nil] at *; omega
  have l1' : (tt ++ [0]).length = 2 * k := by simpa using ht
  have l2 : (t0 :: (addW (tt ++ [0]) (spread y a.tail) false).1).length = (spread y a ++ [0]).length := by
    rw [List.length_cons, length_addW _ l1, l1', List.length_append, length_spread, ha]
    simp; omega
  refine ⟨by
    simp only [oddEvenRow, List.tail_cons, List.headD_cons]
    rw [length_addW _ l2, List.length_cons, length_addW _ l1, l1'], ?_⟩
  have h1 := addW_spec false l1
  have h2 := addW_spec false l2
  have h3 := spread_spec y a
  have b1 := wval_lt (t0 :: tt)
  have b2 := wval_lt a
  have b3 := y.isLt
  rw [List.length_cons, length_addW _ l1, l1', wval_append_zero, Nat.mul_succ, pow_add] at h2
  rw [l1', wval_append_zero] at h1
  rw [ht] at b1; rw [ha] at b2
  have b4 : wval a * y.toNat + 2 ^ (64 * (2 * k)) ≤ 2 ^ (64 * (2 * k)) * 2 ^ 64 := by nlinarith
  simp only [oddEvenRow, List.tail_cons, List.headD_cons, wval, Bool.toNat_false, add_zero] at *
  generalize addW (tt ++ [0]) (spread y a.tail) false = s at *
  generalize addW (t0 :: s.1) (spread y a ++ [0]) false = r at *
  generalize 2 ^ (64 * (2 * k)) = M at *
  obtain ⟨s, c⟩ := s
  obtain ⟨r, d⟩ := r
  cases c <;> cases d <;> simp only [Bool.toNat_false, Bool.toNat_true] at * <;>
    first | exact ⟨by omega, trivial⟩ | omega

/-- STATUS: A square is twice the cross products plus the squares of the words. -/
theorem sq_eq_cross_diag (a : List Word) : wval a * wval a = 2 * crossW a + diagW a := by
  induction a with
  | nil => rfl
  | cons x l ih => simp only [wval, crossW, diagW]; linear_combination 2 ^ 128 * ih

theorem crossW_le (a : List Word) : crossW a ≤ crossW (List.replicate a.length (-1)) := by
  induction a with
  | nil => exact le_rfl
  | cons x l ih =>
    have hw : ∀ l : List Word, wval l ≤ wval (List.replicate l.length (-1)) := fun l => by
      induction l with
      | nil => exact le_rfl
      | cons z l ih =>
        have : z.toNat ≤ (-1 : Word).toNat := Nat.le_of_lt_succ z.isLt
        simp only [wval, List.length_cons, List.replicate_succ]; omega
    have := Nat.mul_le_mul (show x.toNat ≤ (-1 : Word).toNat from Nat.le_of_lt_succ x.isLt) (hw l)
    simp only [crossW, List.length_cons, List.replicate_succ]; omega

set_option exponentiation.threshold 1100 in
/-- STATUS: The cross products of six words, plus six more words, fit eleven words. -/
theorem crossW_six {a : List Word} (h : a.length = 6) : crossW a + 2 ^ 384 ≤ 2 ^ 704 := by
  have := crossW_le a
  rw [h] at this
  exact (Nat.add_le_add_right this _).trans (by decide +kernel)

example : oddEvenRow (-1) [-1, -1] [-1, -1] = ([0, -1, -1], false, false) := by decide

end NistP.Limbs
