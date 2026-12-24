import Refine.MoulinLines.Proof.Calls
import Refine.MoulinLines.Proof.Character
import Refine.MoulinLines.Proof.WindowLoops
/-! # The tables of the mixer -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open paley
/-- The offset of the code is 2c - 1 - m c up to a multiple of the prime. -/
theorem chi_lift {p c m lift : ℕ} (h : lift + m * c + 1 = (m * c / p + 1) * p + 2 * c) (e u : ℕ) :
    chi p (lift + e * c - u) = chi p (c - 1 - u + (e - m + 1) * c) := by
  have h' : (lift : ℤ) + m * c + 1 = (m * c / p + 1 : ℕ) * p + 2 * c := by exact_mod_cast h
  rw [chi, chi, jacobiSym.mod_left, show (lift : ℤ) + e * c - u = c - 1 - u + (e - m + 1) * c + (m * c / p + 1 : ℕ) * p by
    linear_combination h', Int.add_mul_emod_self_right, ← jacobiSym.mod_left]
theorem with_piece_spec (h64 : Words64) (order piece : Usize) {n : ℕ} (hp : (order.val - 1).Prime) (h4 : order.val % 4 = 0)
    (hc : order.val ≤ 2 ^ 30) (hn : n ≤ 16) (hpiece : piece.val = 2 ^ n) :
    Paley.with_piece order piece ⦃ U => Made U order.val n ⦄ := by
  have big := usize_max h64
  have two := hp.two_le
  have four : 4 ≤ order.val := by omega
  have c0 : 0 < piece.val := hpiece ▸ Nat.two_pow_pos n
  have c1 : piece.val ≤ 2 ^ 16 := hpiece ▸ Nat.pow_le_pow_right (by decide) hn
  have c2 : 2 * piece.val = 2 ^ (n + 1) := by rw [hpiece, pow_succ']
  unfold Paley.with_piece
  step with massert_spec _ (show order ≥ 4#usize from four)
  step as ⟨i, hi⟩
  step with massert_spec _ (show i = 0#usize by scalar_tac)
  step as ⟨p, hprime⟩
  step as ⟨len, hlen⟩
  step with new_spec len (n := n + 1) (by omega) (by omega) (hlen.trans c2) as ⟨t, ht⟩
  step with character_spec h64 p (hprime ▸ hp) (by omega) (by omega) as ⟨table, htable⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨m, hm⟩
  have m1 : m.val * piece.val ≤ i3.val := hm ▸ Nat.div_mul_le_self ..
  have m0 : 0 < m.val := hm ▸ Nat.div_pos (by omega) c0
  have m2 : m.val ≤ i3.val := hm ▸ Nat.div_le_self ..
  step as ⟨i4, hi4⟩
  step as ⟨count, hcount⟩
  step as ⟨i5, hi5⟩
  have hi5 : i5.val = piece.val := by rw [hi5]; scalar_tac
  step as ⟨i6, hi6⟩
  step as ⟨f, hf⟩
  step with Circ.inv_spec _ _ hf as ⟨scale, hscale⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have q1 : i8.val * p.val ≤ i7.val := hi8 ▸ Nat.div_mul_le_self ..
  have q2 : i7.val < i8.val * p.val + p.val := hi8 ▸ Nat.lt_div_mul_add (by omega)
  have q3 : i8.val ≤ i7.val := hi8 ▸ Nat.div_le_self ..
  step as ⟨i9, hi9⟩
  have q4 : i9.val * p.val = i8.val * p.val + p.val := by rw [hi9, Nat.succ_mul]
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  step as ⟨lift, hlift⟩
  step as ⟨i15, hi15⟩
  have k1 : count.val * piece.val + piece.val = 2 * (m.val * piece.val) := by
    rw [← Nat.succ_mul, show count.val.succ = 2 * m.val by omega, mul_assoc]
  have k2 : i15.val * count.val = 2 * (count.val * piece.val) := by rw [hi15]; ring
  step as ⟨i16, hi16⟩
  step with zeros_spec as ⟨windows, hwindows⟩
  step as ⟨i17, hi17⟩
  step with zeros_spec as ⟨window, hwindow⟩
  rw [hi16, hi15, c2] at hwindows
  rw [hi17, c2] at hwindow
  step with windows_spec piece p count lift t table scale windows window ht hpiece htable (by omega) hscale hwindows hwindow
    (by omega) (by omega) as ⟨r, hr⟩
  have pieces : m.val = piecesOf order.val n := by rw [hm, hi3, hi2, hprime, hpiece, piecesOf]
  have hcount : count.val = 2 * piecesOf order.val n - 1 := by omega
  refine ⟨rfl, four, hc, ht, pieces, hcount ▸ hr.congr fun j _ => ?_⟩
  rw [windowAt, hi6, hi5, c2, ← pieces, ← hprime]
  have shift : lift.val + m.val * piece.val + 1 = (m.val * piece.val / p.val + 1) * p.val + 2 * piece.val := by
    rw [← hi7, ← hi8, ← hi9]; omega
  simp only [chi_lift shift]
  simp only [hpiece, Nat.cast_pow, Nat.cast_ofNat]
theorem paley_piece : PIECE ⦃ r => r.val = 2 ^ 15 ⦄ := by
  unfold PIECE
  step as ⟨r, hr⟩
  · cases System.Platform.numBits_eq <;> simp [*]
  · rw [hr]; exact Nat.mod_eq_of_lt (by scalar_tac)
theorem paley_new_spec (h64 : Words64) (order : Usize) (hp : (order.val - 1).Prime) (h4 : order.val % 4 = 0)
    (hc : order.val ≤ 2 ^ 30) : Paley.new order ⦃ U => Made U order.val 15 ⦄ := by
  unfold Paley.new
  step with paley_piece as ⟨c, hpiece⟩
  exact with_piece_spec h64 order c hp h4 hc (by decide) hpiece
theorem with_piece_stops {order piece : Usize} {U : Paley} (h : Paley.with_piece order piece = ok U) :
    4 ≤ order.val ∧ order.val % 4 = 0 ∧ ∃ n ≤ 16, piece.val = 2 ^ n := by
  unfold Paley.with_piece at h
  obtain ⟨h4, h⟩ := of_assert h
  obtain ⟨i, hi, h⟩ := of_bind h
  obtain ⟨z, h⟩ := of_assert h
  obtain ⟨p, -, h⟩ := of_bind h
  obtain ⟨len, hlen, h⟩ := of_bind h
  obtain ⟨t, ht, -⟩ := of_bind h
  obtain ⟨n, n1, n17, hn⟩ := new_stops len t ht
  have hi := of_spec (p := fun r => r.val = order.val % 4) (by step*) hi
  refine ⟨h4, by rw [← hi, z]; rfl, n - 1, by omega, ?_⟩
  have : 2 * piece.val = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel n1, ← hn, mul_val hlen]; rfl
  omega
theorem made_stops (order piece : Usize) (U : Paley) : (Paley.new order = ok U → 4 ≤ order.val ∧ order.val % 4 = 0) ∧
    (Paley.with_piece order piece = ok U → 4 ≤ order.val ∧ order.val % 4 = 0 ∧ ∃ n ≤ 16, piece.val = 2 ^ n) := by
  refine ⟨fun h => ?_, with_piece_stops⟩
  unfold Paley.new at h
  obtain ⟨c, -, h⟩ := of_bind h
  exact ⟨(with_piece_stops h).1, (with_piece_stops h).2.1⟩
end Refine.MoulinLines
