import NistP.Small.Extra.ShortenBits
/-! # The functions that shorten calls -/
namespace NistP.Small.Shorten
open NistP.Edge
set_option exponentiation.threshold 700
theorem le_word (r i : ℕ) : le (8 * (i + 1)) r = le (8 * i) r ++ le 8 (r / 2 ^ (64 * i) % 2 ^ 64) := by
  rw [show 2 ^ 64 = 256 ^ 8 from rfl, le_mod]
  simp [le, Nat.mul_add, List.range_add, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, ← Nat.mul_assoc]
theorem low_word (a i : ℕ) : a % 2 ^ (64 * (i + 1)) = a % 2 ^ (64 * i) + 2 ^ (64 * i) * (a / 2 ^ (64 * i) % 2 ^ 64) := by rw [Nat.mul_succ, pow_add, Nat.mod_mul]

/-- The borrow into place k of a − b -/
@[irreducible] def borrow (a b k : ℕ) : ℕ := (decide (a % 2 ^ k < b % 2 ^ k)).toNat
theorem less_low (a b : ℕ) {k} (h : k ≤ 576) : less a b % 2 ^ k + b % 2 ^ k = a % 2 ^ k + 2 ^ k * borrow a b k := by
  have e : less a b + b ≡ a [MOD 2 ^ k] := Nat.ModEq.of_dvd (pow_dvd_pow 2 h) (by unfold less Nat.ModEq; omega)
  have p := Nat.two_pow_pos k
  have h1 := Nat.mod_lt (less a b) p; have h2 := Nat.mod_lt a p; have h3 := Nat.mod_lt b p
  rw [Nat.ModEq, Nat.add_mod] at e
  unfold borrow
  by_cases c : less a b % 2 ^ k + b % 2 ^ k < 2 ^ k
  · rw [Nat.mod_eq_of_lt c] at e; rw [decide_eq_false (by omega)]; simpa
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e; rw [decide_eq_true (by omega)]; simp; omega
theorem less_word (a b : ℕ) {i} (h : i < 9) : less a b / 2 ^ (64 * i) % 2 ^ 64 + b / 2 ^ (64 * i) % 2 ^ 64 + borrow a b (64 * i) = a / 2 ^ (64 * i) % 2 ^ 64 + 2 ^ 64 * borrow a b (64 * (i + 1)) := by
  have e := less_low a b (k := 64 * i) (by omega); have f := less_low a b (k := 64 * (i + 1)) (by omega)
  rw [low_word, low_word, low_word, show 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 by rw [Nat.mul_succ, pow_add]] at f
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (64 * i)); linarith
theorem borrow_le (a b k : ℕ) : borrow a b k ≤ 1 := by unfold borrow; exact Bool.toNat_le _
theorem borrowed {A B c r d : ℕ} (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) (hc : c ≤ 1) (hr : r < 2 ^ 64) (e : r + B + c = A + 2 ^ 64 * d) {D}
    (h : ((A + (2 ^ 128 - B)) % 2 ^ 128 + (2 ^ 128 - c)) % 2 ^ 128 = D) : D % 2 ^ 64 = r ∧ D >>> 64 &&& 1 = d := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; omega
/-- The carry into word i of s·a -/
@[irreducible] def carry (s a i : ℕ) : ℕ := s * (a % 2 ^ (64 * i)) / 2 ^ (64 * i)
theorem carried {s : ℕ} (h : s < 2 ^ 64) (a i : ℕ) {p} (e : carry s a i + s * (a / 2 ^ (64 * i) % 2 ^ 64) = p) :
    p < 2 ^ 128 ∧ p % 2 ^ 64 = s * a / 2 ^ (64 * i) % 2 ^ 64 ∧ p / 2 ^ 64 = carry s a (i + 1) := by
  unfold carry at *
  have T := Nat.two_pow_pos (64 * i)
  have z : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by rw [Nat.mul_succ, pow_add]
  obtain rfl : p = s * (a % 2 ^ (64 * (i + 1))) / 2 ^ (64 * i) := by rw [← e, low_word, Nat.mul_add, Nat.mul_left_comm, Nat.add_mul_div_left _ _ T]
  refine ⟨Nat.div_lt_of_lt_mul ?_, ?_, by rw [Nat.div_div_eq_div_mul, z]⟩
  · calc _ < 2 ^ 64 * 2 ^ (64 * (i + 1)) := Nat.mul_lt_mul'' h (Nat.mod_lt _ (Nat.two_pow_pos _))
      _ = _ := by rw [z]; ring
  · conv_rhs => rw [← Nat.mod_add_div a (2 ^ (64 * (i + 1))), Nat.mul_add, Nat.mul_left_comm, z, Nat.mul_assoc, Nat.add_mul_div_left _ _ T, Nat.add_mul_mod_self_left, ← z]

variable {P : Program} {X : Outside} {ρ γ} (hP : P.Has text ρ γ) {m : Mem} {w x y : Ptr} {a b s t k : ℕ}
include hP

theorem sub (hw : m.room w 72 8 = true) (hx : m.ok x 72 8 = true) (rx : m.read x 72 = bytes (le 72 a)) (hy : m.ok y 72 8 = true) (ry : m.read y 72 = bytes (le 72 b))
    (ha : a < 2 ^ 576) (hb : b < 2 ^ 576) (ax : w.blk = x.blk ∧ w.off = x.off ∨ w.blk ≠ x.blk ∨ w.off + 72 ≤ x.off ∨ x.off + 72 ≤ w.off)
    (ay : w.blk = y.blk ∧ w.off = y.off ∨ w.blk ≠ y.blk ∨ w.off + 72 ≤ y.off ∨ y.off + 72 ≤ w.off) :
    Ran P X (ρ "fastp_sub") [.ptr w, .ptr x, .ptr y] m (.int (decide (a < b)).toNat) (m.write w (bytes (le 72 (less a b)))) := by
  edge_enter hP
  edge
  edge_loop (fun i : ℕ => [(3, .int (borrow a b (64 * i))), (4, .int i)]) (fun i : ℕ => m.write w (bytes (le (8 * i) (less a b)))) (fun i => i ≤ 9) (fun i => 9 - i)
  · edge_again 0
    all_goals simp [le, bytes, borrow, Nat.mod_one]
  edge_turn i hi
  have b0 := borrow_le a b (64 * i)
  edge
  edge_split h0
  · have wa := word a h0; have wb := word b h0
    have e := less_word a b h0; have b1 := borrow_le a b (64 * (i + 1))
    edge [wa, wb]
    edge_again (i + 1)
    · rw [le_word]; congr 2; omega
    · rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; congr 1; omega
  · obtain rfl : i = 9 := by omega
    edge
    rw [borrow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at b0 ⊢
    congr 1; omega

theorem under (hx : m.ok x 72 8 = true) (rx : m.read x 72 = bytes (le 72 a)) (hy : m.ok y 72 8 = true) (ry : m.read y 72 = bytes (le 72 b)) (ha : a < 2 ^ 576) (hb : b < 2 ^ 576) :
    Ran P X (ρ "curve.c:under") [.ptr x, .ptr y] m (.int (decide (a < b)).toNat) m := by
  have s := @sub P X ρ γ hP
  edge_enter hP
  edge calls [s]

theorem negate (hl : P.Loaded m) (hx : m.room x 72 8 = true) (rx : m.read x 72 = bytes (le 72 a)) (ha : a < 2 ^ 576) :
    Ran P X (ρ "curve.c:negate") [.ptr x] m .unset (m.write x (bytes (le 72 (less 0 a)))) := by
  have s := @sub P X ρ γ hP
  have d : m.Data (γ 0) 8 (bytes (le 72 0)) := hP.block hl 0 (by decide)
  edge_enter hP
  edge calls [s]

theorem combine (hw : m.room w 72 8 = true) (hx : m.ok x 72 8 = true) (rx : m.read x 72 = bytes (le 72 a)) (hy : m.ok y 72 8 = true) (ry : m.read y 72 = bytes (le 72 b))
    (_ha : a < 2 ^ 576) (_hb : b < 2 ^ 576) (hs : s < 2 ^ 64) (ht : t < 2 ^ 64) (ax : w.blk = x.blk ∧ w.off = x.off ∨ w.blk ≠ x.blk ∨ w.off + 72 ≤ x.off ∨ x.off + 72 ≤ w.off)
    (ay : w.blk = y.blk ∧ w.off = y.off ∨ w.blk ≠ y.blk ∨ w.off + 72 ≤ y.off ∨ y.off + 72 ≤ w.off) :
    Ran P X (ρ "curve.c:combine") [.ptr w, .int s, .ptr x, .int t, .ptr y] m .unset (m.write w (bytes (le 72 (comb s a t b)))) := by
  edge_enter hP
  edge
  edge_loop (fun i : ℕ => [(5, .int (carry s a i)), (6, .int (carry t b i)), (7, .int (borrow (s * a) (t * b) (64 * i))), (8, .int i)])
    (fun i : ℕ => m.write w (bytes (le (8 * i) (comb s a t b)))) (fun i => i ≤ 9) (fun i => 9 - i)
  · edge_again 0
    all_goals simp [le, bytes, borrow, carry, Nat.mod_one]
  edge_turn i hi
  have b0 := borrow_le (s * a) (t * b) (64 * i)
  edge
  edge_split h0
  · have wa := word a h0; have wb := word b h0
    edge [wa, wb]
    obtain ⟨p1, p2, p3⟩ := carried hs a i rfl; obtain ⟨q1, q2, q3⟩ := carried ht b i rfl
    obtain ⟨r1, r2⟩ := borrowed (Nat.mod_lt _ (Nat.two_pow_pos 64)) (Nat.mod_lt _ (Nat.two_pow_pos 64)) b0 (Nat.mod_lt _ (Nat.two_pow_pos 64)) (less_word (s * a) (t * b) h0) rfl
    rw [← Nat.mod_eq_of_lt p1] at p2 p3; rw [← Nat.mod_eq_of_lt q1] at q2 q3
    rw [← Nat.shiftRight_eq_div_pow] at p3 q3
    simp only [Nat.reducePow] at p2 p3 q2 q3 r1 r2
    rw [p2, p3, q2, q3, r1, r2]
    clear wa wb p1 p2 p3 q1 q2 q3 r1 r2
    edge_again (i + 1)
    rw [le_word]; rfl
  · obtain rfl : i = 9 := by omega
    edge

end NistP.Small.Shorten
