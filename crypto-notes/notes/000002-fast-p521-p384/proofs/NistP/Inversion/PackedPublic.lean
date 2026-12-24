import NistP.Inversion.PackedSteps

/-!
# Steps with a public sign; one negation for two steps; layouts of the counter
-/
namespace NistP.Inversion

variable {γ : Type} {C : Counter γ} {Y : Int}

/-- A step whose negation register `n` needs to be right only if the step can be an exchange. -/
theorem publicStepWith_eq (hC : C.Works Y) (add inc : Bool) {s : State} (hs : s.Fits (2 ^ 56))
    (hy : |s.y| ≤ Y) {n : γ} (hn : 0 ≤ s.y → n = C.enc (-s.y)) :
    publicStepWith C add inc n (publicRegs C s) = publicRegs C (step (publicKind add inc) s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨hh, odd, even⟩ := scaled_facts (G := word (128 * s.g)) (.inl rfl) h3 h4
  rw [abs_le] at hy
  obtain ⟨-, ci, ct⟩ := hC s.y hy.1 hy.2
  simp only [publicStepWith, publicRegs, hh, ct, ci, step, publicKind]
  rcases Int.emod_two_eq_zero_or_one s.g with hg | hg <;> by_cases hy' : 0 ≤ s.y <;>
  (first | rw [(even hg).1 _ (by omega)] | rw [(odd hg).1]) <;>
  cases add <;> cases inc <;>
  simp [hg, hy', cmov, word_add, word_sub, sign, bit, hn] <;> (apply word_congr; omega)

/-- STATUS: For every layout of the counter that works up to `Y`, odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`
and `|y| ≤ Y`, one repetition of the step with public sign and
increment performs the divstep of that kind. -/
theorem publicStep_eq (hC : C.Works Y) (add inc : Bool) {s : State} (hs : s.Fits (2 ^ 56))
    (hy : |s.y| ≤ Y) :
    publicStep C add inc (publicRegs C s) = publicRegs C (step (publicKind add inc) s) :=
  publicStepWith_eq hC add inc hs hy fun _ => (hC s.y (abs_le.1 hy).1 (abs_le.1 hy).2).1

/-- The negation made before a step without increment also serves the next step. -/
theorem neg_serves_next (add : Bool) (s : State) :
    0 ≤ (step (publicKind add false) s).y → -s.y = -(step (publicKind add false) s).y := by
  unfold step publicKind; split_ifs <;> simp [bit]; omega

/-- STATUS: Three steps with two negations of the counter equal three steps of the rule of period
three, for every layout of the counter that works up to `Y`, odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`
and `|y| + 2 ≤ Y`. -/
theorem threeSteps_eq (hC : C.Works Y) {s : State} (hs : s.Fits (2 ^ 56)) (hy : |s.y| + 2 ≤ Y) :
    threeSteps C (publicRegs C s) = publicRegs C (run periodThree s 3) := by
  have y1 := step_y_abs_le (publicKind false false) s
  have y2 := step_y_abs_le (publicKind false true) (step (publicKind false false) s)
  have f1 := hs.step (by norm_num) (publicKind false false)
  have f2 := f1.step (by norm_num) (publicKind false true)
  have hy0 : |s.y| ≤ Y := by omega
  have hn : C.neg (publicRegs C s).c = C.enc (-s.y) := (hC s.y (abs_le.1 hy0).1 (abs_le.1 hy0).2).1
  simp only [threeSteps]
  rw [hn, publicStepWith_eq hC _ _ hs hy0 fun _ => rfl,
    publicStepWith_eq hC _ _ f1 (by omega) fun h => by rw [neg_serves_next _ _ h]]
  exact publicStep_eq hC _ _ f2 (by omega)

theorem periodThree_drop (m : Nat) : periodThree.drop (3 * m) = periodThree := by
  funext k; simp [Rule.drop, periodThree]

theorem run_periodThree_succ (s : State) (m : Nat) :
    run periodThree s (3 * (m + 1)) = run periodThree (run periodThree s (3 * m)) 3 := by
  rw [Nat.mul_succ, run_add, periodThree_drop]

/-- One step in three has no increment: the counter grows by at most 2 in three steps. -/
theorem periodThree_y_abs_le (s : State) (m : Nat) :
    |(run periodThree s (3 * m)).y| ≤ |s.y| + 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [run_periodThree_succ]
    generalize run periodThree s (3 * m) = t at ih
    have y1 : |(step (publicKind false false) t).y| ≤ |t.y| := by
      unfold step publicKind; split_ifs <;> simp [bit]
    have y2 := step_y_abs_le (publicKind false true) (step (publicKind false false) t)
    have y3 := step_y_abs_le (publicKind true true)
      (step (publicKind false true) (step (publicKind false false) t))
    show |(step (publicKind true true) (step (publicKind false true)
      (step (publicKind false false) t))).y| ≤ _
    push_cast; omega

/-- STATUS: `m` blocks of three steps with two negations each perform `3 m` steps of the rule of
period three, for every layout that works up to `Y`, odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`
and `|y| + 2 m ≤ Y`. -/
theorem threeSteps_run (hC : C.Works Y) {s : State} (hs : s.Fits (2 ^ 56)) (m : Nat)
    (hy : |s.y| + 2 * m ≤ Y) :
    Nat.repeat (threeSteps C) m (publicRegs C s) = publicRegs C (run periodThree s (3 * m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    push_cast at hy
    have := periodThree_y_abs_le s m
    rw [Nat.repeat, ih (by omega), run_periodThree_succ]
    exact threeSteps_eq hC (hs.run (by norm_num) _ _) (by omega)

/-! ### The layouts -/

/-- The sign flag of `bzhi` by the low byte of `128 g`. -/
theorem msb_bzhi {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (x : BitVec w) (g : Int) :
    (bzhi x (word (128 * g))).msb = (decide (g % 2 = 1) && x.msb) := by
  rcases Int.emod_two_eq_zero_or_one g with hg | hg
  · rw [bzhi_zero h0 x (by omega)]; simp [hg]
  · rw [bzhi_high hw x (by omega)]; simp [hg]

theorem ofInt32_toNat (a : Int) : ((BitVec.ofInt 32 a).toNat : Int) = a % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt]; omega

theorem ofInt32_congr {a b : Int} (h : (a - b) % 2 ^ 32 = 0) :
    BitVec.ofInt 32 a = BitVec.ofInt 32 b := by
  apply BitVec.eq_of_toNat_eq
  have := ofInt32_toNat a; have := ofInt32_toNat b; omega

theorem msb_ofInt32 (a : Int) : (BitVec.ofInt 32 a).msb = decide (2 ^ 31 ≤ a % 2 ^ 32) := by
  have := ofInt32_toNat a
  rw [BitVec.msb_eq_decide]; congr 1; apply propext; omega

theorem flag_eq {g y : Int} {P : Prop} [Decidable P] (h : P ↔ 0 ≤ y) :
    (decide (g % 2 = 1) && decide P) = decide (g % 2 = 1 ∧ 0 ≤ y) := by simp [h]

/-- STATUS: The counter `2^63 + y` in 64 bits works for `|y| < 2^63`. -/
theorem biased64_works : biased64.Works (2 ^ 63 - 1) := by
  intro y h1 h2
  simp only [biased64, word_neg, word_add_one]
  refine ⟨word_congr (by omega), word_congr (by omega), fun g => ?_⟩
  rw [msb_bzhi (by norm_num) le_rfl, msb_word]; exact flag_eq (by omega)

/-- STATUS: The counter `2^31 + 2 y` in 32 bits works for `|y| < 2^30`. -/
theorem biased32_works : biased32.Works (2 ^ 30 - 1) := by
  intro y h1 h2
  simp only [biased32]
  refine ⟨?_, ?_, fun g => ?_⟩
  · rw [← BitVec.ofInt_neg]; exact ofInt32_congr (by omega)
  · rw [show (2 : BitVec 32) = BitVec.ofInt 32 2 from rfl, ← BitVec.ofInt_add]
    exact ofInt32_congr (by omega)
  · rw [msb_bzhi (by norm_num) (by norm_num), msb_ofInt32]; exact flag_eq (by omega)

theorem toInt_byte (a : Int) : ((word a).setWidth 8).toInt = (a + 128) % 256 - 128 := by
  have := word_toNat a
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]; split_ifs <;> omega

/-- STATUS: The counter read as a signed byte, tested by the overflow flag, works for `|y| ≤ 127`. -/
theorem byteCounter_works : byteCounter.Works 127 := by
  intro y h1 h2
  simp only [byteCounter, word_neg, word_add_one, true_and]
  intro g
  rw [overflowCmp8, BitVec.ssubOverflow, toInt_byte, toInt_byte, ← Bool.decide_or]
  congr 1; apply propext; omega

theorem toNat_rotateRight_half {k : Nat} (hk : 0 < k) (x : BitVec (k + k)) :
    (x.rotateRight k).toNat = x.toNat / 2 ^ k + 2 ^ k * (x.toNat % 2 ^ k) := by
  have hx : x.toNat / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact x.isLt)
  rw [BitVec.toNat_rotateRight, Nat.mod_eq_of_lt (by omega : k < k + k), Nat.add_sub_cancel,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_add, Nat.mul_mod_mul_right, Nat.or_comm,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

/-- A rotation by half the width exchanges the halves. -/
theorem rotateRight_halves {k : Nat} (hk : 0 < k) {lo hi : Int} (l0 : 0 ≤ lo) (l1 : lo < 2 ^ k)
    (h0 : 0 ≤ hi) (h1 : hi < 2 ^ k) :
    (BitVec.ofInt (k + k) (lo + 2 ^ k * hi)).rotateRight k = BitVec.ofInt (k + k) (hi + 2 ^ k * lo) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le l0
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have ha : a < 2 ^ k := by exact_mod_cast l1
  have hb : b < 2 ^ k := by exact_mod_cast h1
  have lt : ∀ {a b : Nat}, a < 2 ^ k → b < 2 ^ k → a + 2 ^ k * b < 2 ^ (k + k) := by
    intro a b ha hb; rw [pow_add]; nlinarith
  apply BitVec.eq_of_toNat_eq
  rw [toNat_rotateRight_half hk]
  norm_cast
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt ha hb),
    Nat.mod_eq_of_lt (lt hb ha)]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt ha,
    Nat.mod_eq_of_lt ha, Nat.zero_add]

/-- STATUS: The counter and its negative in the halves of a 64-bit word: a rotation by 32 negates, adding
`1 - 2^32` increments, bit 31 is the sign; for `|y| < 2^31`. -/
theorem paired64_works : paired64.Works (2 ^ 31 - 1) := by
  intro y h1 h2
  simp only [paired64, word_add]
  refine ⟨?_, word_congr (by omega), fun g => ?_⟩
  · have := rotateRight_halves (k := 32) (by norm_num) (lo := 2 ^ 31 + y) (hi := 2 ^ 31 - y)
      (by omega) (by omega) (by omega) (by omega)
    refine this.trans (word_congr ?_); omega
  · have e := word_toNat (2 ^ 31 + y + 2 ^ 32 * (2 ^ 31 - y))
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    have : (((word (2 ^ 31 + y + 2 ^ 32 * (2 ^ 31 - y))).toNat % 2 ^ 32 : Nat) : Int) = 2 ^ 31 + y := by
      rw [Int.natCast_emod, e]; omega
    rw [msb_bzhi (by norm_num) (by norm_num), BitVec.msb_eq_decide, BitVec.toNat_setWidth]
    exact flag_eq (by omega)

/-- STATUS: The same in the halves of a 32-bit word, for `|y| < 2^15`. -/
theorem paired32_works : paired32.Works (2 ^ 15 - 1) := by
  intro y h1 h2
  simp only [paired32]
  refine ⟨?_, ?_, fun g => ?_⟩
  · have := rotateRight_halves (k := 16) (by norm_num) (lo := 2 ^ 15 - y) (hi := 2 ^ 15 + y)
      (by omega) (by omega) (by omega) (by omega)
    rw [add_comm (2 ^ 15 - y)] at this
    refine this.trans (ofInt32_congr ?_); omega
  · rw [← BitVec.ofInt_add]; exact ofInt32_congr (by omega)
  · rw [msb_bzhi (by norm_num) (by norm_num), msb_ofInt32,
      Int.emod_eq_of_lt (b := 2 ^ 32) (by omega) (by omega)]
    exact flag_eq (by omega)

/-- STATUS: The same for code that counts `2 y`, for `|y| < 2^14`. -/
theorem paired32Doubled_works : paired32Doubled.Works (2 ^ 14 - 1) := by
  intro y h1 h2
  simp only [paired32Doubled]
  refine ⟨?_, ?_, fun g => ?_⟩
  · have := rotateRight_halves (k := 16) (by norm_num) (lo := 2 ^ 15 - 2 * y) (hi := 2 ^ 15 + 2 * y)
      (by omega) (by omega) (by omega) (by omega)
    rw [add_comm (2 ^ 15 - 2 * y)] at this
    refine this.trans (ofInt32_congr ?_); omega
  · rw [← BitVec.ofInt_add]; exact ofInt32_congr (by omega)
  · rw [msb_bzhi (by norm_num) (by norm_num), msb_ofInt32,
      Int.emod_eq_of_lt (b := 2 ^ 32) (by omega) (by omega)]
    exact flag_eq (by omega)

/-- STATUS: Three steps with the byte counter kept as `y - 1`, both negations being complements, equal
three steps of the rule of period three while `|y| ≤ 125`
(odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`). -/
theorem threeStepsByte_eq {s : State} (hs : s.Fits (2 ^ 56)) (hy : |s.y| ≤ 125) :
    threeStepsByte (byteRegs s) = byteRegs (run periodThree s 3) := by
  have hC := byteCounter_works
  have y1 := step_y_abs_le (publicKind false false) s
  have y2 := step_y_abs_le (publicKind false true) (step (publicKind false false) s)
  have f1 := hs.step (by norm_num) (publicKind false false)
  have f2 := f1.step (by norm_num) (publicKind false true)
  have e0 : (⟨(byteRegs s).a, (byteRegs s).g, (byteRegs s).c + 1⟩ : Regs Word) =
      publicRegs byteCounter s := by
    simp only [byteRegs, publicRegs, byteCounter, word_add_one, sub_add_cancel]
  have hn : ~~~(byteRegs s).c = byteCounter.enc (-s.y) := by
    simp only [byteRegs, byteCounter, word_not]; congr 1; ring
  simp only [threeStepsByte]
  rw [e0, hn, publicStepWith_eq hC _ _ hs (by omega) fun _ => rfl,
    publicStepWith_eq hC _ _ f1 (by omega) fun h => by rw [neg_serves_next _ _ h]]
  show _ = byteRegs (step (publicKind true true) (step (publicKind false true)
    (step (publicKind false false) s)))
  generalize step (publicKind false true) (step (publicKind false false) s) = t at f2 y2
  have hy2 : |t.y| ≤ 127 := by omega
  have e := publicStep_eq hC true true f2 hy2
  have ea := congrArg Regs.a e
  have eg := congrArg Regs.g e
  obtain ⟨-, -, ct⟩ := hC t.y (abs_le.1 hy2).1 (abs_le.1 hy2).2
  simp only [publicStep, publicStepWith, publicRegs, byteRegs, Regs.mk.injEq] at ea eg ⊢
  refine ⟨ea, eg, ?_⟩
  rw [ct]
  simp only [byteCounter, word_not, step, publicKind]
  rcases Int.emod_two_eq_zero_or_one t.g with hg | hg <;> by_cases hy' : 0 ≤ t.y <;>
    simp [hg, hy', cmov, bit]

/-- STATUS: `m` such blocks perform `3 m` steps of the rule of period three if `|y| + 2 m ≤ 127`
(same ranges of `f` and `g`). -/
theorem threeStepsByte_run {s : State} (hs : s.Fits (2 ^ 56)) (m : Nat) (hy : |s.y| + 2 * m ≤ 127) :
    Nat.repeat threeStepsByte m (byteRegs s) = byteRegs (run periodThree s (3 * m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    push_cast at hy
    have := periodThree_y_abs_le s m
    rw [Nat.repeat, ih (by omega), run_periodThree_succ]
    exact threeStepsByte_eq (hs.run (by norm_num) _ _) (by omega)

end NistP.Inversion
