import Refine.SeedEngine.Proof.Wire
/-! # Packed values are read again, and what is read packs to the same bytes -/
namespace Refine.LargeEngine.Proof.Lists
open Rust Refine.SeedEngine Refine.SeedEngine.Proof
open Common (Bytes)

theorem le_number (b : Bytes) : le b.length (number b) = b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number b) / 256 = number b by omega, ih]
    congr 1
    exact Fin.ext (by simp [Fin.ofNat])
theorem split_succ (w c n : ℕ) : split w (c + 1) n = n % 2 ^ w :: split w c (n / 2 ^ w) := by
  simp only [split, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, pow_zero, Nat.div_one, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm]
theorem ofDigits_split (w c : ℕ) {n : ℕ} (h : n < 2 ^ (w * c)) : Nat.ofDigits (2 ^ w) (split w c n) = n := by
  induction c generalizing n with
  | zero => simp [split] at h ⊢; omega
  | succ c ih =>
    rw [split_succ, Nat.ofDigits_cons, ih, Nat.mod_add_div]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← pow_add]
    exact h
theorem split_ofDigits {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : split w l.length (Nat.ofDigits (2 ^ w) l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    rw [List.length_cons, split_succ, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add, ih fun y hy => h y (by simp [hy])]
theorem split_lt (w c n : ℕ) : ∀ x ∈ split w c n, x < 2 ^ w := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ (Nat.two_pow_pos w)
theorem split_length (w c n : ℕ) : (split w c n).length = c := by simp [split]
theorem pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
theorem unpack_some {w c b l} (h : unpack w c b = some l) :
    b.length = (c * w + 7) / 8 ∧ l.length = c ∧ (∀ x ∈ l, x < 2 ^ w) ∧ pack w l = b := by
  unfold unpack at h
  split at h
  · rename_i e
    cases h
    exact ⟨e.1, split_length .., split_lt _ _ _, by rw [pack, ofDigits_split _ _ e.2, split_length, ← e.1, le_number]⟩
  · cases h
theorem unpack_pack {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : unpack w l.length (pack w l) = some l := by
  have lt := Put.ofDigits_lt h
  have e : number (pack w l) = Nat.ofDigits (2 ^ w) l := by
    rw [pack, number_le, Nat.mod_eq_of_lt]
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
    exact lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm w]; omega))
  rw [unpack, if_pos ⟨pack_length .., e ▸ lt⟩, e, split_ofDigits h]
theorem unpackQ_some {c b l} (h : unpackQ c b = some l) :
    b.length = (c * 23 + 7) / 8 ∧ l.length = c ∧ (∀ x ∈ l, x < q) ∧ pack 23 l = b := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨a, b, -, d⟩ := unpack_some h1
  exact ⟨a, b, by simpa using h2, d⟩
theorem unpackQ_pack {l : List ℕ} (h : ∀ x ∈ l, x < q) : unpackQ l.length (pack 23 l) = some l := by
  rw [unpackQ, unpack_pack fun x hx => (h x hx).trans (by norm_num)]
  simpa [Option.filter] using h

end Refine.LargeEngine.Proof.Lists
