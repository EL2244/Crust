import Refine.SeedEngine.Proof.CheckBits.Defs
/-! # Transposition -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof

/-- A distance of a swap. -/
def Gap (J : ℕ) : Prop := J = 32 ∨ J = 16 ∨ J = 8 ∨ J = 4 ∨ J = 2 ∨ J = 1
theorem mask_bits {J : ℕ} (h : Gap J) : ∀ i < 64, ((2 ^ 64 - 1) / (2 ^ J + 1)).testBit i = decide (i / J % 2 = 0) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem swap_low {J m : ℕ} (h : Gap J) (hm : ∀ i < 64, m.testBit i = decide (i / J % 2 = 0)) (a b : ℕ) {i : ℕ} (hi : i < 64) :
    (a ^^^ (((a >>> J ^^^ b) &&& m) <<< J % 2 ^ 64)).testBit i = (if i / J % 2 = 1 then b else a).testBit (i - J * (i / J % 2)) := by
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    hm _ (by omega)]
  by_cases c : i / J % 2 = 1
  · have : J ≤ i ∧ (i - J) / J % 2 = 0 := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_pos c, c, mul_one, show J + (i - J) = i by omega]
    simp [hi, this]
  · have c0 : i / J % 2 = 0 := by omega
    have : ¬ (J ≤ i ∧ (i - J) / J % 2 = 0) := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_neg c, c0, mul_zero, Nat.sub_zero]
    by_cases d : J ≤ i
    · simp [show ¬ (i - J) / J % 2 = 0 from fun e => this ⟨d, e⟩]
    · simp [d]
theorem swap_high {J m : ℕ} (h : Gap J) (hm : ∀ i < 64, m.testBit i = decide (i / J % 2 = 0)) (a b : ℕ) {i : ℕ} (hi : i < 64) :
    (b ^^^ ((a >>> J ^^^ b) &&& m)).testBit i = (if i / J % 2 = 1 then b else a).testBit (i - J * (i / J % 2) + J) := by
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hm _ hi]
  by_cases c : i / J % 2 = 1
  · have : J ≤ i := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_pos c, c, mul_one, show i - J + J = i by omega]
    simp
  · have c0 : i / J % 2 = 0 := by omega
    rw [if_neg c, c0, mul_zero, Nat.sub_zero, add_comm i J]
    cases b.testBit i <;> simp
/-- x and y are a and b after a swap at the distance J. -/
def Swapped (J : ℕ) (a b x y : k.K) : Prop := ∀ w < 4, ∀ i < 64,
  kb x w i = kb (if i / J % 2 = 1 then b else a) w (i - J * (i / J % 2)) ∧
  kb y w i = kb (if i / J % 2 = 1 then b else a) w (i - J * (i / J % 2) + J)
theorem swap_spec (J : Usize) (h : Gap J.val) (a b : k.K) : check.bits.swap J a b ⦃ p => Swapped J.val a b p.1 p.2 ⦄ := by
  have hJ : 1 ≤ J.val ∧ J.val ≤ 32 := by rcases h with h | h | h | h | h | h <;> omega
  have hp : 2 ^ J.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hJ.2
  unfold check.bits.swap
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ J.val := by
    rw [hi, Gaps.size64, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i1, h1⟩
  step as ⟨m, hm⟩
  have hm : ∀ i < 64, m.val.testBit i = decide (i / J.val % 2 = 0) := by
    rw [hm, h1, hi]; exact mask_bits h
  unfold check.bits.swap_loop
  refine spec_bind (index_loop _ (fun n (s : k.K × k.K × Array U64 4#usize × Array U64 4#usize) => s.1 = a ∧ s.2.1 = b ∧ ∀ w < n, ∀ i < 64,
      kb s.2.2.1 w i = kb (if i / J.val % 2 = 1 then b else a) w (i - J.val * (i / J.val % 2)) ∧
      kb s.2.2.2 w i = kb (if i / J.val % 2 = 1 then b else a) w (i - J.val * (i / J.val % 2) + J.val))
    (fun p => Swapped J.val a b p.1 p.2) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro w it it' ⟨a', b', x, y⟩ hw e ⟨rfl, rfl, I⟩
    have hw : w.val < 4 := hw
    simp only [check.bits.swap_loop.body, e, bind_tc_ok, lift]
    step with Gaps.read_array as ⟨u, hu⟩
    step as ⟨u1, hu1⟩
    step with Gaps.read_array as ⟨v, hv⟩
    step with Gaps.read_array as ⟨u', hu'⟩
    step as ⟨t, ht⟩
    step as ⟨x', hx⟩
    step with Gaps.read_array as ⟨v', hv'⟩
    step as ⟨y', hy⟩
    refine ⟨_, rfl, rfl, rfl, fun j hj i hi => ?_⟩
    dsimp only
    rw [kb, kb, kb, kb, hx, hy, Gaps.get_array _ _ (by scalar_tac), Gaps.get_array _ _ (by scalar_tac)]
    split
    · subst j
      simp only [UScalar.val_xor, UScalar.val_and, ht, hu1, Gaps.size64, hu, hu', hv, hv']
      rw [swap_low h hm _ _ hi, swap_high h hm _ _ hi]
      split <;> exact ⟨rfl, rfl⟩
    · exact I j (by omega) i hi
  · rintro it it' ⟨a', b', x, y⟩ e ⟨-, -, I⟩
    simp only [check.bits.swap_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  · rintro ⟨x, y⟩ hp
    exact (spec_ok _).2 hp

/-- The entry and the bit from which two steps take bit j of entry e. -/
def src (A B e j : ℕ) : ℕ := e / 4 + 16 * (j / B % 2) + 32 * (j / A % 2)
def pos (A B e j : ℕ) : ℕ := j - B * (j / B % 2) + B * (e % 2) - A * (j / A % 2) + A * (e / 2 % 2)
def Pair (A B : ℕ) : Prop := (A = 32 ∧ B = 16) ∨ (A = 8 ∧ B = 4) ∨ (A = 2 ∧ B = 1)
theorem two_swaps {A B : ℕ} (h : Pair A B) (v : ℕ → k.K) (i : ℕ) {a b c d x0 x1 x2 x3 : k.K} (h1 : Swapped A (v i) (v (i + 32)) a c)
    (h2 : Swapped A (v (i + 16)) (v (i + 48)) b d) (h3 : Swapped B a b x0 x1) (h4 : Swapped B c d x2 x3) {w j : ℕ} (hw : w < 4)
    (hj : j < 64) : kb x0 w j = kb (v (src A B (4 * i) j)) w (pos A B (4 * i) j) ∧
      kb x1 w j = kb (v (src A B (4 * i + 1) j)) w (pos A B (4 * i + 1) j) ∧
      kb x2 w j = kb (v (src A B (4 * i + 2) j)) w (pos A B (4 * i + 2) j) ∧
      kb x3 w j = kb (v (src A B (4 * i + 3) j)) w (pos A B (4 * i + 3) j) := by
  have f : j - B * (j / B % 2) < 64 ∧ j - B * (j / B % 2) + B < 64 ∧ (j - B * (j / B % 2)) / A % 2 = j / A % 2 ∧
      (j - B * (j / B % 2) + B) / A % 2 = j / A % 2 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨f1, f2, f3, f4⟩ := f
  have g1 := h1 w hw _ f1
  have g2 := h1 w hw _ f2
  have g3 := h2 w hw _ f1
  have g4 := h2 w hw _ f2
  rw [f3] at g1 g3
  rw [f4] at g2 g4
  rw [(h3 w hw j hj).1, (h3 w hw j hj).2, (h4 w hw j hj).1, (h4 w hw j hj).2]
  simp only [src, pos, show 4 * i / 4 = i by omega, show (4 * i + 1) / 4 = i by omega, show (4 * i + 2) / 4 = i by omega,
    show (4 * i + 3) / 4 = i by omega, show 4 * i % 2 = 0 by omega, show (4 * i + 1) % 2 = 1 by omega, show (4 * i + 2) % 2 = 0 by omega,
    show (4 * i + 3) % 2 = 1 by omega, show 4 * i / 2 % 2 = 0 by omega, show (4 * i + 1) / 2 % 2 = 0 by omega,
    show (4 * i + 2) / 2 % 2 = 1 by omega, show (4 * i + 3) / 2 % 2 = 1 by omega, mul_zero, mul_one, add_zero]
  rcases Nat.mod_two_eq_zero_or_one (j / A) with p | p <;> rcases Nat.mod_two_eq_zero_or_one (j / B) with q | q <;>
    simp only [p, q, zero_ne_one, if_true, if_false, mul_zero, mul_one, add_zero, add_assoc, Nat.reduceAdd] at g1 g2 g3 g4 ⊢ <;>
    simp only [g1, g2, g3, g4, and_self]
theorem steps_spec (A B : Usize) (h : Pair A.val B.val) (v out : Array k.K 64#usize) : check.bits.steps A B v out
    ⦃ r => ∀ e < 64, ∀ w < 4, ∀ j < 64, kb r.val[e]! w j = kb v.val[src A.val B.val e j]! w (pos A.val B.val e j) ⦄ := by
  have gA : Gap A.val := by unfold Gap; rcases h with h | h | h <;> omega
  have gB : Gap B.val := by unfold Gap; rcases h with h | h | h <;> omega
  unfold check.bits.steps check.bits.steps_loop
  refine index_loop _ (fun n r => ∀ e < 4 * n, ∀ w < 4, ∀ j < 64,
    kb r.val[e]! w j = kb v.val[src A.val B.val e j]! w (pos A.val B.val e j)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e I
    have hi : i.val < 16 := hi
    simp only [check.bits.steps_loop.body, e, bind_tc_ok]
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    have h1 : i1.val = i.val := by rw [h1, h0]; omega
    step with Gaps.read_array as ⟨k1, e1⟩
    step as ⟨i2, h2⟩
    step with Gaps.read_array as ⟨k2, e2⟩
    refine spec_bind (swap_spec A gA k1 k2) ?_
    rintro ⟨a, c⟩ s1
    step as ⟨i3, h3⟩
    step with Gaps.read_array as ⟨k3, e3⟩
    step as ⟨i4, h4⟩
    step with Gaps.read_array as ⟨k4, e4⟩
    refine spec_bind (swap_spec A gA k3 k4) ?_
    rintro ⟨b, d⟩ s2
    refine spec_bind (swap_spec B gB a b) ?_
    rintro ⟨x0, x1⟩ s3
    step as ⟨i5, h5⟩
    step as ⟨o1, q1⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨o2, q2⟩
    refine spec_bind (swap_spec B gB c d) ?_
    rintro ⟨x2, x3⟩ s4
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨o3, q3⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step as ⟨o4, q4⟩
    refine ⟨_, rfl, fun n hn w hw j hj => ?_⟩
    rw [e1, e2, h2, h1] at s1
    rw [e3, e4, h3, h4, h1] at s2
    obtain ⟨t0, t1, t2, t3⟩ := two_swaps h (fun n => v.val[n]!) i.val s1 s2 s3 s4 hw hj
    rw [q4, Gaps.get_array _ _ (by show _ < 64; omega), q3, Gaps.get_array _ _ (by show _ < 64; omega), q2,
      Gaps.get_array _ _ (by show _ < 64; omega), q1, Gaps.get_array _ _ (by show _ < 64; omega)]
    split_ifs with c3 c2 c1 c0
    · rw [show n = 4 * i.val + 3 by omega]; exact t3
    · rw [show n = 4 * i.val + 2 by omega]; exact t2
    · rw [show n = 4 * i.val + 1 by omega]; exact t1
    · rw [show n = 4 * i.val by omega]; exact t0
    · exact I n (by omega) w hw j hj
  · rintro it it' x e I
    simp only [check.bits.steps_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem three_steps : ∀ e < 64, ∀ j < 64, src 2 1 e j < 64 ∧ pos 2 1 e j < 64 ∧
    src 8 4 (src 2 1 e j) (pos 2 1 e j) < 64 ∧ pos 8 4 (src 2 1 e j) (pos 2 1 e j) < 64 ∧
    src 32 16 (src 8 4 (src 2 1 e j) (pos 2 1 e j)) (pos 8 4 (src 2 1 e j) (pos 2 1 e j)) = j ∧
    pos 32 16 (src 8 4 (src 2 1 e j) (pos 2 1 e j)) (pos 8 4 (src 2 1 e j) (pos 2 1 e j)) = e := by decide +kernel
theorem transpose_spec (v out : Array k.K 64#usize) : check.bits.transpose v out ⦃ _ r => Turned r v ⦄ := by
  unfold check.bits.transpose
  refine spec_bind (steps_spec _ _ (.inl ⟨rfl, rfl⟩) v out) fun a ha => ?_
  refine spec_bind (steps_spec _ _ (.inr (.inl ⟨rfl, rfl⟩)) a v) fun b hb => ?_
  refine spec_bind (steps_spec _ _ (.inr (.inr ⟨rfl, rfl⟩)) b a) fun c hc => ?_
  refine (spec_ok _).2 fun w hw i hi j hj => ?_
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := three_steps i hi j hj
  exact (hc i hi w hw j hj).trans ((hb _ t1 w hw _ t2).trans ((ha _ t3 w hw _ t4).trans (congrArg₂ (fun s p => kb v.val[s]! w p) t5 t6)))

theorem sum_blocks (f : ℕ → K) (n b : ℕ) : ∑ i ∈ range (b * n), f i = ∑ w ∈ range n, ∑ j ∈ range b, f (b * w + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
theorem sum_words (f : ℕ → K) : ∑ i ∈ range 256, f i = ∑ w ∈ range 4, ∑ j ∈ range 64, f (64 * w + j) := by
  simpa only [Nat.reduceMul] using sum_blocks f 4 64
theorem turnSum_eq {t rows : Array (Array k.K 64#usize) 4#usize} (h : ∀ w < 4, Turned t.val[w]! rows.val[w]!) {l : ℕ} (hl : l < 256) :
    turnSum t l = rowSum rows l := by
  rw [rowSum, turnSum, sum_words]
  refine sum_congr rfl fun w hw => ?_
  rw [digits_eq gen (w := 64) (UScalar.hBounds _), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj : j < 64 := by simpa using hj
  have := h w (by simpa using hw) (l / 64) (by omega) (l % 64) (by omega) j hj
  rw [show (64 * w + j) / 64 = w by omega, show (64 * w + j) % 64 = j by omega, B_eq, ← this, kb, pow_add, pow_mul]
  ring
theorem turn_spec (s : check.bits.Sums) : check.bits.Sums.turn s ⦃ r => ∀ l < 256, turnSum r.turned l = rowSum s.rows l ⦄ := by
  unfold check.bits.Sums.turn check.bits.Sums.turn_loop
  refine index_loop _ (fun n r => (∀ w < n, Turned r.turned.val[w]! s.rows.val[w]!) ∧ ∀ w, n ≤ w → r.rows.val[w]! = s.rows.val[w]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨I1, I2⟩
    have hi : i.val < 4 := hi
    simp only [check.bits.Sums.turn_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    step as ⟨a1, back1, ha1, hb1⟩
    refine spec_bind (transpose_spec a a1) ?_
    rintro ⟨a2, a3⟩ ht
    refine (spec_ok _).2 ⟨_, rfl, fun w hw => ?_, fun w hw => ?_⟩
    · rw [hb1, Gaps.get_array _ _ (by scalar_tac)]
      split
      · subst w
        rw [← I2 _ le_rfl, getElem!_pos x.rows.val _ (by scalar_tac), ← ha]
        exact ht
      · exact I1 w (by omega)
    · rw [hb, Gaps.get_array _ _ (by scalar_tac), if_neg (by omega)]
      exact I2 w (by omega)
  · rintro it it' x e ⟨I1, -⟩
    simp only [check.bits.Sums.turn_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => turnSum_eq I1 hl⟩
theorem take_row (s : check.bits.Sums) (out : Slice k.K) (r : Usize) (hr : r.val < 64) (h : out.val.length = 256)
    (I : ∀ l < 256, l % 64 < r.val → elK out.val[l]! = turnSum s.turned l) :
    check.bits.Sums.take_loop0_loop0 ⟨0#usize, 4#usize⟩ s out r
      ⦃ p => p.1 = s ∧ p.2.val.length = 256 ∧ ∀ l < 256, l % 64 < r.val + 1 → elK p.2.val[l]! = turnSum s.turned l ⦄ := by
  unfold check.bits.Sums.take_loop0_loop0
  refine index_loop _ (fun n (x : Slice k.K) => x.val.length = 256 ∧
    ∀ l < 256, l % 64 < r.val ∨ (l % 64 = r.val ∧ l / 64 < n) → elK x.val[l]! = turnSum s.turned l) _ _ _ _ (by simp)
    ⟨h, fun l hl c => I l hl (by simpa using c)⟩ ?_ ?_
  · rintro q it it' x hq e ⟨I1, I2⟩
    have hq : q.val < 4 := hq
    simp only [check.bits.Sums.take_loop0_loop0.body, e, bind_tc_ok]
    iterate 4 step with Gaps.read_array
    step with Gaps.read_array as ⟨u0, h0⟩
    iterate 4 step with Gaps.read_array
    step with Gaps.read_array as ⟨u1, h1⟩
    iterate 4 step with Gaps.read_array
    step with Gaps.read_array as ⟨u2, h2⟩
    iterate 4 step with Gaps.read_array
    step with Gaps.read_array as ⟨u3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, I1], fun l hl c => ?_⟩
    rw [hy, Slice.set_val_eq, Gaps.get_set _ (by omega)]
    split
    · subst_vars
      rw [elK, Array.make_val, Gaps.four_list, turnSum, show i5.val % 64 = r.val by omega, show i5.val / 64 = q.val by omega]
      simp [sum_range_succ]
    · exact I2 l hl (by omega)
  · rintro it it' x e ⟨I1, I2⟩
    simp only [check.bits.Sums.take_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, I1, fun l hl c => I2 l hl (by simp; omega)⟩
theorem take_spec (s : check.bits.Sums) (out : Slice k.K) (h : out.val.length = 256) :
    check.bits.Sums.take s out ⦃ r => r.val.length = 256 ∧ ∀ l < 256, elK r.val[l]! = turnSum s.turned l ⦄ := by
  unfold check.bits.Sums.take
  step as ⟨o, back, h1, h2, h3⟩
  unfold check.bits.Sums.take_loop0
  refine spec_bind (index_loop _ (fun n (p : check.bits.Sums × Slice k.K) => p.1 = s ∧ p.2.val.length = 256 ∧
    ∀ l < 256, l % 64 < n → elK p.2.val[l]! = turnSum s.turned l)
    (fun x => x.val.length = 256 ∧ ∀ l < 256, elK x.val[l]! = turnSum s.turned l) _ _ _ (by simp) ⟨rfl, by simpa using h2, by simp⟩ ?_ ?_) ?_
  · rintro r it it' ⟨s', x⟩ hr e ⟨rfl, I1, I2⟩
    simp only [check.bits.Sums.take_loop0.body, e, bind_tc_ok]
    refine spec_bind (take_row _ x r hr I1 I2) ?_
    rintro ⟨s2, y⟩ hy
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  · rintro it it' ⟨s', x⟩ e ⟨-, I1, I2⟩
    simp only [check.bits.Sums.take_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1, fun l hl => I2 l hl (by simp; omega)⟩
  · rintro x ⟨I1, I2⟩
    refine (spec_ok _).2 ?_
    have : (back x).val = x.val := by
      rw [h3, List.setSlice!]; simp [h, I1]
    rw [this]
    exact ⟨I1, I2⟩

end Refine.SeedEngine.Batch.Proof.Bits
