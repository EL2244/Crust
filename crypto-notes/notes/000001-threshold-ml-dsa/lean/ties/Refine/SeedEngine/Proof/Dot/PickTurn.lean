import Refine.SeedEngine.Proof.Dot.Base
import Refine.SeedEngine.Proof.Lanes
/-! # Transposition of bits and bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]

/-- The bit from which an exchange at the distance s under the mask M takes bit i. -/
def from' (s M i : ℕ) : ℕ := if M.testBit i then s + i else if s ≤ i ∧ M.testBit (i - s) then i - s else i
theorem delta {s M : ℕ} (h : ∀ i < 64, ¬ (M.testBit i ∧ s ≤ i ∧ M.testBit (i - s))) (x : ℕ) {i : ℕ} (hi : i < 64) :
    (x ^^^ (((x ^^^ x >>> s) &&& M) ^^^ ((x ^^^ x >>> s) &&& M) <<< s % 2 ^ 64)).testBit i = x.testBit (from' s M i) := by
  have := h i hi
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, from']
  by_cases a : M.testBit i
  · have : ¬ (s ≤ i ∧ M.testBit (i - s)) := fun e => this ⟨a, e⟩
    by_cases b : s ≤ i
    · have c : M.testBit (i - s) = false := by simpa [b] using this
      simp [a, c]
    · simp [a, b]
  · by_cases b : s ≤ i
    · by_cases c : M.testBit (i - s)
      · simp [a, b, c, hi, show s + (i - s) = i by omega, Bool.xor_comm (x.testBit (i - s))]
      · simp [a, b, c]
    · simp [a, b]
theorem three : ∀ i < 64, from' 28 4042322160 i < 64 ∧ from' 14 225176545447116 (from' 28 4042322160 i) < 64 ∧
    from' 7 47851476196393130 (from' 14 225176545447116 (from' 28 4042322160 i)) = 8 * (i % 8) + i / 8 := by decide +kernel
theorem turn_spec (x : U64) : pick.turn x ⦃ r => ∀ i < 64, r.val.testBit i = x.val.testBit (8 * (i % 8) + i / 8) ⦄ := by
  unfold pick.turn
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨a3, e3⟩
  step as ⟨a4, e4⟩
  step as ⟨a5, e5⟩
  step as ⟨x1, e6⟩
  have h1 : x1.val = x.val ^^^ (((x.val ^^^ x.val >>> 7) &&& 47851476196393130) ^^^
      ((x.val ^^^ x.val >>> 7) &&& 47851476196393130) <<< 7 % 2 ^ 64) := by
    simp only [e6, e5, e4, e3, e2, e1, UScalar.val_xor, UScalar.val_and, size64]; rfl
  clear e1 e2 e3 e4 e5 e6
  step as ⟨b1, e1⟩
  step as ⟨b2, e2⟩
  step as ⟨b3, e3⟩
  step as ⟨b4, e4⟩
  step as ⟨b5, e5⟩
  step as ⟨x2, e6⟩
  have h2 : x2.val = x1.val ^^^ (((x1.val ^^^ x1.val >>> 14) &&& 225176545447116) ^^^
      ((x1.val ^^^ x1.val >>> 14) &&& 225176545447116) <<< 14 % 2 ^ 64) := by
    simp only [e6, e5, e4, e3, e2, e1, UScalar.val_xor, UScalar.val_and, size64]; rfl
  clear e1 e2 e3 e4 e5 e6
  step as ⟨c1, e1⟩
  step as ⟨c2, e2⟩
  step as ⟨c3, e3⟩
  step as ⟨c4, e4⟩
  step as ⟨c5, e5⟩
  have h3 : (c4 ^^^ c5).val = x2.val ^^^ (((x2.val ^^^ x2.val >>> 28) &&& 4042322160) ^^^
      ((x2.val ^^^ x2.val >>> 28) &&& 4042322160) <<< 28 % 2 ^ 64) := by
    simp only [e5, e4, e3, e2, e1, UScalar.val_xor, UScalar.val_and, size64, Nat.xor_assoc]; rfl
  intro i hi
  obtain ⟨t1, t2, t3⟩ := three i hi
  rw [h3, delta (by decide +kernel) _ hi, h2, delta (by decide +kernel) _ t1, h1, delta (by decide +kernel) _ t2, t3]

theorem mask_bits {J : ℕ} (h : J = 32 ∨ J = 16 ∨ J = 8) : ∀ i < 64, ((2 ^ 64 - 1) / (2 ^ J + 1)).testBit i = decide (i / J % 2 = 0) := by
  rcases h with rfl | rfl | rfl <;> decide +kernel
theorem swap_low {J m : ℕ} (h : J = 32 ∨ J = 16 ∨ J = 8) (hm : ∀ i < 64, m.testBit i = decide (i / J % 2 = 0)) (a b : ℕ) {i : ℕ}
    (hi : i < 64) :
    (a ^^^ (((a >>> J ^^^ b) &&& m) <<< J % 2 ^ 64)).testBit i = (if i / J % 2 = 1 then b else a).testBit (i - J * (i / J % 2)) := by
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    hm _ (by omega)]
  by_cases c : i / J % 2 = 1
  · have : J ≤ i ∧ (i - J) / J % 2 = 0 := by rcases h with rfl | rfl | rfl <;> omega
    rw [if_pos c, c, mul_one, show J + (i - J) = i by omega]
    simp [hi, this]
  · have c0 : i / J % 2 = 0 := by omega
    have : ¬ (J ≤ i ∧ (i - J) / J % 2 = 0) := by rcases h with rfl | rfl | rfl <;> omega
    rw [if_neg c, c0, mul_zero, Nat.sub_zero]
    by_cases d : J ≤ i
    · simp [show ¬ (i - J) / J % 2 = 0 from fun e => this ⟨d, e⟩]
    · simp [d]
theorem swap_high {J m : ℕ} (h : J = 32 ∨ J = 16 ∨ J = 8) (hm : ∀ i < 64, m.testBit i = decide (i / J % 2 = 0)) (a b : ℕ) {i : ℕ}
    (hi : i < 64) :
    (b ^^^ ((a >>> J ^^^ b) &&& m)).testBit i = (if i / J % 2 = 1 then b else a).testBit (i - J * (i / J % 2) + J) := by
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hm _ hi]
  by_cases c : i / J % 2 = 1
  · have : J ≤ i := by rcases h with rfl | rfl | rfl <;> omega
    rw [if_pos c, c, mul_one, show i - J + J = i by omega]
    simp
  · have c0 : i / J % 2 = 0 := by omega
    rw [if_neg c, c0, mul_zero, Nat.sub_zero, add_comm i J]
    cases b.testBit i <;> simp

/-- Bit i of word e. -/
def tb (v : Array U64 8#usize) (e i : ℕ) : Bool := (v.val[e]!).val.testBit i
/-- r is v after an exchange of the words a and b at the distance J. -/
def Swapped (J a b : ℕ) (v r : Array U64 8#usize) : Prop := ∀ e < 8, ∀ i < 64, tb r e i =
  if e = a then tb v (if i / J % 2 = 1 then b else a) (i - J * (i / J % 2))
  else if e = b then tb v (if i / J % 2 = 1 then b else a) (i - J * (i / J % 2) + J) else tb v e i
theorem swap_spec (J : Usize) (h : J.val = 32 ∨ J.val = 16 ∨ J.val = 8) (v : Array U64 8#usize) (a b : Usize) (ha : a.val < 8)
    (hb : b.val < 8) (ne : a.val ≠ b.val) : pick.swap J v a b ⦃ Swapped J.val a.val b.val v ⦄ := by
  have hJ : 1 ≤ J.val ∧ J.val ≤ 32 := by omega
  have hp : 2 ^ J.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hJ.2
  have lv : v.val.length = 8 := by simp
  unfold pick.swap
  step as ⟨x, ex⟩
  step as ⟨i1, e1⟩
  step as ⟨y, ey⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have e4 : i4.val = 2 ^ J.val := by
    rw [e4, size64, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i5, e5⟩
  step as ⟨m, hm⟩
  have hm : ∀ i < 64, m.val.testBit i = decide (i / J.val % 2 = 0) := by
    rw [hm, e5, e4]; exact mask_bits h
  step as ⟨t, et⟩
  step as ⟨i7, e7⟩
  step as ⟨x', ex'⟩
  step as ⟨i9, e9⟩
  step as ⟨v1, ev1⟩
  step as ⟨y', ey'⟩
  step as ⟨i11, e11⟩
  step as ⟨r, er⟩
  have gx : x.val = (v.val[a.val]!).val := by rw [ex, getElem!_pos v.val _ (by omega)]
  have gx' : x'.val = (v.val[a.val]!).val := by rw [ex', getElem!_pos v.val _ (by omega)]
  have gy : y.val = (v.val[b.val]!).val := by rw [ey, getElem!_pos v.val _ (by omega)]
  have gy' : y'.val = (v.val[b.val]!).val := by
    rw [ey', getElem!_pos v.val _ (by omega)]; simp [ev1, List.getElem_set_ne ne]
  have gt : t.val = ((v.val[a.val]!).val >>> J.val ^^^ (v.val[b.val]!).val) &&& m.val := by
    simp only [et, e3, e1, UScalar.val_xor, UScalar.val_and, gx, gy]
  intro e he i hi
  have get : r.val[e]! = if e = b.val then i11 else if e = a.val then i9 else v.val[e]! := by
    simp only [er, ev1, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set, lv]
    split_ifs <;> first | rfl | omega
  unfold tb
  rw [get]
  by_cases c : e = a.val
  · rw [if_neg (by omega), if_pos c, if_pos c, e9, UScalar.val_xor, e7, size64, gx', gt, swap_low h hm _ _ hi]
    split <;> rfl
  · rw [if_neg c, if_neg c]
    split
    · rw [e11, UScalar.val_xor, gy', gt, swap_high h hm _ _ hi]
      split <;> rfl
    · rfl

/-- The word and the bit from which exchanges between words at the distance d take bit i of word e. -/
def src (d e i : ℕ) : ℕ := e - d * (e / d % 2) + d * (i / (8 * d) % 2)
def pos (d e i : ℕ) : ℕ := i - 8 * d * (i / (8 * d) % 2) + 8 * d * (e / d % 2)
/-- The first n pairs are exchanged. -/
def Stage (d n : ℕ) (v r : Array U64 8#usize) : Prop := ∀ e < 8, ∀ i < 64, tb r e i =
  if e % d + d * (e / (2 * d)) < n then tb v (src d e i) (pos d e i) else tb v e i
theorem Stage.next {d n a b J : ℕ} (hd : d = 4 ∨ d = 2 ∨ d = 1) (hn : n < 4) (hJ : J = 8 * d) (ha : a = n % d + 2 * d * (n / d))
    (hb : b = a + d) {v x r} (h : Stage d n v x) (s : Swapped J a b x r) : Stage d (n + 1) v r := by
  intro e he i hi
  rw [s e he i hi]
  subst hJ hb
  have f1 : a < 8 ∧ a + d < 8 ∧ a % d + d * (a / (2 * d)) = n ∧ (a + d) % d + d * ((a + d) / (2 * d)) = n ∧ a / d % 2 = 0 ∧
      (a + d) / d % 2 = 1 ∧ i - 8 * d * (i / (8 * d) % 2) + 8 * d < 64 ∧ 0 < d ∧
      (e % d + d * (e / (2 * d)) = n → e = a ∨ e = a + d) := by rcases hd with rfl | rfl | rfl <;> omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := f1
  have old : ∀ j < 64, tb x (if i / (8 * d) % 2 = 1 then a + d else a) j = tb v (a + d * (i / (8 * d) % 2)) j := fun j hj => by
    rcases Nat.mod_two_eq_zero_or_one (i / (8 * d)) with p | p
    · rw [if_neg (by omega), h _ a1 _ hj, if_neg (by omega), p, mul_zero, add_zero]
    · rw [if_pos p, h _ a2 _ hj, if_neg (by omega), p, mul_one]
  by_cases c1 : e = a
  · subst c1
    rw [if_pos rfl, old _ (by omega), if_pos (by omega), src, pos, a5]; simp
  rw [if_neg c1]
  by_cases c2 : e = a + d
  · subst c2
    rw [if_pos rfl, old _ a7, if_pos (by omega), src, pos, a6]; simp
  rw [if_neg c2, h e he i hi]
  exact if_congr (by omega) rfl rfl
theorem three_stages : ∀ e < 8, ∀ i < 64, src 1 e i < 8 ∧ pos 1 e i < 64 ∧ src 2 (src 1 e i) (pos 1 e i) < 8 ∧
    pos 2 (src 1 e i) (pos 1 e i) < 64 ∧ src 4 (src 2 (src 1 e i) (pos 1 e i)) (pos 2 (src 1 e i) (pos 1 e i)) = i / 8 ∧
    pos 4 (src 2 (src 1 e i) (pos 1 e i)) (pos 2 (src 1 e i) (pos 1 e i)) = 8 * e + i % 8 := by decide +kernel
theorem and_two : ∀ i < 4, i &&& 2 = 2 * (i / 2) := by decide
theorem turn_bytes_spec (v : Array U64 8#usize) :
    pick.turn_bytes v ⦃ r => ∀ e < 8, ∀ i < 64, tb r e i = tb v (i / 8) (8 * e + i % 8) ⦄ := by
  unfold pick.turn_bytes pick.turn_bytes_loop0 pick.turn_bytes_loop1 pick.turn_bytes_loop2
  refine spec_bind (index_loop _ (fun n r => Stage 4 n v r) (Stage 4 4 v) _ _ _ (by simp) (fun e _ i _ => by simp) ?_ ?_) fun v1 h1 => ?_
  · rintro i it it' x hi e I
    have hi : i.val < 4 := hi
    simp only [pick.turn_bytes_loop0.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind (swap_spec _ (.inl rfl) x i j (by omega) (by omega) (by omega)) fun r s => ?_
    exact (spec_ok _).2 ⟨_, rfl, I.next (.inl rfl) hi rfl (by omega) hj s⟩
  · rintro it it' x e I
    simp only [pick.turn_bytes_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  refine spec_bind (index_loop _ (fun n r => Stage 2 n v1 r) (Stage 2 4 v1) _ _ _ (by simp) (fun e _ i _ => by simp) ?_ ?_) fun v2 h2 => ?_
  · rintro i it it' x hi e I
    have hi : i.val < 4 := hi
    have := and_two _ hi
    simp only [pick.turn_bytes_loop1.body, e, bind_tc_ok]
    step as ⟨i1, g1⟩
    have g1 : i1.val = 2 * (i.val / 2) := by rw [g1, UScalar.val_and]; exact this
    step as ⟨i2, g2⟩
    step as ⟨i3, g3⟩
    have g3 : i3.val = 2 * (i.val / 2) := by rw [g3, UScalar.val_and]; exact this
    step as ⟨i4, g4⟩
    step as ⟨i5, g5⟩
    refine spec_bind (swap_spec _ (.inr (.inl rfl)) x i2 i5 (by omega) (by omega) (by omega)) fun r s => ?_
    exact (spec_ok _).2 ⟨_, rfl, I.next (.inr (.inl rfl)) hi rfl (by omega) (by omega) s⟩
  · rintro it it' x e I
    simp only [pick.turn_bytes_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  refine spec_mono (index_loop _ (fun n r => Stage 1 n v2 r) (Stage 1 4 v2) _ _ _ (by simp) (fun e _ i _ => by simp) ?_ ?_) fun v3 h3 => ?_
  · rintro i it it' x hi e I
    have hi : i.val < 4 := hi
    simp only [pick.turn_bytes_loop2.body, e, bind_tc_ok]
    step as ⟨i1, g1⟩
    step as ⟨i2, g2⟩
    step as ⟨i3, g3⟩
    refine spec_bind (swap_spec _ (.inr (.inr rfl)) x i1 i3 (by omega) (by omega) (by omega)) fun r s => ?_
    exact (spec_ok _).2 ⟨_, rfl, I.next (.inr (.inr rfl)) hi rfl (by omega) (by omega) s⟩
  · rintro it it' x e I
    simp only [pick.turn_bytes_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  intro e he i hi
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := three_stages e he i hi
  rw [h3 e he i hi, if_pos (by omega), h2 _ a1 _ a2, if_pos (by omega), h1 _ a3 _ a4, if_pos (by omega), a5, a6]

end Refine.SeedEngine.Batch.Proof.Dots
