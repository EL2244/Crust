import NistP.Inversion.Matrix
import NistP.Inversion.PackedWords

/-!
# The word programs perform half-delta divsteps

For the masked steps on half of `-f` and the steps that select by `bzhi` (the steps with a public
sign are in `PackedPublic.lean`): one repetition performs
`step halfKind` on every state that fits, and `n` repetitions perform `run halfDelta`.  All proofs are
by cases on the parity of `g` and the sign of the counter, followed by linear arithmetic; no SAT solver
is used.
-/
namespace NistP.Inversion

/-- Every step keeps `Fits B` for even `B`. -/
theorem State.Fits.step {B : Int} {s : State} (h : s.Fits B) (hB : B % 2 = 0) (k : Kind) :
    (step k s).Fits B := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  unfold State.Fits
  rcases step_cases k s h0 with h | h | h
  · omega
  · rcases sign_cases k.swapAdd with e | e <;> rw [e] at h <;> omega
  · rcases sign_cases k.keepAdd with e | e <;> rw [e] at h <;> omega

theorem State.Fits.run {B : Int} {s : State} (h : s.Fits B) (hB : B % 2 = 0) (r : Rule) (n : Nat) :
    (run r s n).Fits B := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step hB _

/-- The half-delta step as four linear cases. -/
theorem half_cases (s : State) :
    (s.g % 2 = 0 ∧ 0 ≤ s.y ∧ step halfKind s = ⟨s.y + 1, s.f, s.g / 2⟩) ∨
    (s.g % 2 = 0 ∧ s.y < 0 ∧ step halfKind s = ⟨s.y + 1, s.f, s.g / 2⟩) ∨
    (s.g % 2 = 1 ∧ 0 ≤ s.y ∧ step halfKind s = ⟨-s.y, s.g, (s.g - s.f) / 2⟩) ∨
    (s.g % 2 = 1 ∧ s.y < 0 ∧ step halfKind s = ⟨s.y + 1, s.f, (s.g + s.f) / 2⟩) := by
  unfold step halfKind
  rcases Int.emod_two_eq_zero_or_one s.g with h | h <;> by_cases hy : 0 ≤ s.y <;>
    simp [h, hy, sign, bit, sub_eq_add_neg] <;> omega

/-- From one step to `n` steps, for a relation indexed by the step number. -/
theorem repeat_rep {α : Type} {F : α → α} {R : Nat → α → State → Prop} {r : Rule} {B Y : Int}
    (hB : B % 2 = 0)
    (hstep : ∀ i w s, R i w s → s.Fits B → |s.y| < Y → R (i + 1) (F w) (step (r i) s))
    {w : α} {s : State} (h : R 0 w s) (hs : s.Fits B) (n : Nat) (hy : |s.y| + n ≤ Y) :
    R n (Nat.repeat F n w) (run r s n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    push_cast at hy
    have := run_y_abs_le r s n
    exact hstep n _ _ (ih (by omega)) (hs.run hB r n) (by omega)

/-- Closes `word a = word b` by arithmetic modulo `2^64`. -/
local macro "word_eq" : tactic => `(tactic| first | exact True.intro | rfl | (apply word_congr; omega))

/-! ### The masked steps on half of the negated `f` -/

theorem halved_step {s : State} (hs : s.Fits (2 ^ 63)) (hy : |s.y| < 2 ^ 62) :
    halvedStep (halvedRegs s) = halvedRegs (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  rw [abs_lt] at hy
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, halvedStep, halvedRegs, word_and_one, hg, sar_one h3 h4, word_neg] <;>
  first | rw [sar_63_neg (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]
  all_goals
    simp only [neg_zero, and_word_zero, and_word_ones, xor_word_zero, xor_word_ones, word_sub,
      word_sub_one, Regs.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> word_eq

/-- STATUS: `n` repetitions of the twelve-operation masked step (registers `(-f-1)/2`, `g`, `-(y+1)`)
perform `n` half-delta divsteps, for all odd `|f| ≤ 2^63`, `-2^63 ≤ g < 2^63`
and `|y| + n ≤ 2^62`. -/
theorem halved_run {s : State} (hs : s.Fits (2 ^ 63)) (n : Nat) (hy : |s.y| + n ≤ 2 ^ 62) :
    Nat.repeat halvedStep n (halvedRegs s) = halvedRegs (run halfDelta s n) :=
  repeat_rep (R := fun _ w s => w = halvedRegs s) (by norm_num)
    (fun _ _ _ h hs hy => h ▸ halved_step hs hy) rfl hs n hy

theorem halvedNot_step {s : State} (hs : s.Fits (2 ^ 63)) (hy : |s.y| < 2 ^ 62) :
    halvedNotStep (halvedNotRegs s) = halvedNotRegs (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  rw [abs_lt] at hy
  have hh := sar_one (a := -s.g - 1) (by omega) (by omega)
  have p0 : s.g % 2 = 0 → (-s.g - 1) % 2 - 1 = 0 := by omega
  have p1 : s.g % 2 = 1 → (-s.g - 1) % 2 - 1 = -1 := by omega
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, halvedNotStep, halvedNotRegs, word_and_one, hh, word_sub_one] <;>
  (first | rw [p0 hg] | rw [p1 hg]) <;>
  first | rw [sar_63_neg (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]
  all_goals
    simp only [and_word_zero, and_word_ones, xor_word_zero, xor_word_ones, word_sub, word_add,
      word_sub_one, Regs.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> word_eq

/-- STATUS: The same for the variant that keeps `g` complemented. -/
theorem halvedNot_run {s : State} (hs : s.Fits (2 ^ 63)) (n : Nat) (hy : |s.y| + n ≤ 2 ^ 62) :
    Nat.repeat halvedNotStep n (halvedNotRegs s) = halvedNotRegs (run halfDelta s n) :=
  repeat_rep (R := fun _ w s => w = halvedNotRegs s) (by norm_num)
    (fun _ _ _ h hs hy => h ▸ halvedNot_step hs hy) rfl hs n hy

/-! ### Steps that select by `bzhi` -/

/-- What the shift and `bzhi` make of the register `128 g + e`. -/
theorem scaled_facts {G : Word} {g : Int} (hG : G = word (128 * g) ∨ G = word (128 * g + 1))
    (h3 : -2 ^ 56 ≤ g) (h4 : g < 2 ^ 56) :
    sar G 1 = word (64 * g) ∧
    (g % 2 = 1 → (∀ x : Word, bzhi x G = x) ∧ signTest8 (word (-1)) G = true) ∧
    (g % 2 = 0 → (∀ a, a % 2 = 0 → bzhi (word a) G = word 0) ∧ signTest8 (word (-1)) G = false ∧
      ∀ a, bzhi (word a) G = word 0 ∨ bzhi (word a) G = word 1) := by
  rcases hG with rfl | rfl
  · refine ⟨by rw [sar_one (by omega) (by omega)]; word_eq, fun h => ⟨fun x => bzhi_high le_rfl x (by omega), ?_⟩,
      fun h => ⟨fun a _ => bzhi_word_zero _ (by omega), ?_, fun a => .inl (bzhi_word_zero _ (by omega))⟩⟩ <;>
    rw [signTest8_ones] <;> simp <;> omega
  · refine ⟨by rw [sar_one (by omega) (by omega)]; word_eq, fun h => ⟨fun x => bzhi_high le_rfl x (by omega), ?_⟩,
      fun h => ⟨fun a ha => by rw [bzhi_word_one _ (by omega), ha], ?_, fun a => ?_⟩⟩
    · rw [signTest8_ones]; simp; omega
    · rw [signTest8_ones]; simp; omega
    · rw [bzhi_word_one _ (by omega)]
      rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem cmov_true {α : Type} (a b : α) : cmov true a b = a := rfl
theorem cmov_false {α : Type} (a b : α) : cmov false a b = b := rfl

/-- Closes the three parts of a representation with a stray bit. -/
local macro "rep_eq" : tactic => `(tactic| first
  | word_eq | (left; word_eq) | (right; word_eq))

theorem ten_step {w : Regs Word} {s : State} (h : TenRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 62) : TenRep (tenStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  have nz : decide (64 * s.f % 2 ^ 64 ≠ 0) = true := by simp; omega
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, tenStep, TenRep, ScaledRep, ha, hc, hh] <;>
  (first | rw [(even hg).1 _ (by omega)] | rw [(odd hg).1]) <;>
  first | rw [sar_63_neg (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]
  all_goals
    simp only [carryCmp_ones, carryCmp_zero, nz, xor_word_zero, xor_word_ones, word_sub, word_neg,
      word_add_one, Int.zero_emod, ne_eq, not_true, decide_false, cmov_true, cmov_false]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

/-- STATUS: `n` repetitions of the ten-instruction step (`64 f`, `128 g + e`, counter `y`, exchange by
the carry of one comparison) perform `n` half-delta divsteps, for all odd `|f| ≤ 2^56` and
`-2^56 ≤ g < 2^56`, and `|y| + n ≤ 2^62`. -/
theorem ten_run {w : Regs Word} {s : State} (h : TenRep w s) (hs : s.Fits (2 ^ 56)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 62) : TenRep (Nat.repeat tenStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => TenRep) (by norm_num) (fun _ _ _ h hs hy => ten_step h hs hy) h hs n hy

theorem tenTest_step {w : Regs Word} {s : State} (h : BiasedRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 62) : BiasedRep (tenTestStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, tenTestStep, BiasedRep, ScaledRep, ha, hc, hh] <;>
  (first | rw [(even hg).1 _ (by omega)] | rw [(odd hg).1]) <;>
  (first
    | (rw [sar_63_high (by omega) (by omega)]; first | rw [(even hg).2.1] | rw [(odd hg).2])
    | rw [sar_63_nonneg (by omega) (by omega), signTest8_zero])
  all_goals
    simp only [xor_word_zero, xor_word_ones, word_add, word_neg, word_add_one, cmov_true, cmov_false]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

/-- STATUS: The same for the ten-instruction step with the counter `2^63 + y` and the exchange by the
sign flag of a byte-wide test. -/
theorem tenTest_run {w : Regs Word} {s : State} (h : BiasedRep w s) (hs : s.Fits (2 ^ 56)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 62) : BiasedRep (Nat.repeat tenTestStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => BiasedRep) (by norm_num) (fun _ _ _ h hs hy => tenTest_step h hs hy)
    h hs n hy

theorem msb_small {x : Word} (h : x = word 0 ∨ x = word 1) : x.msb = false := by
  rcases h with rfl | rfl <;> rfl

theorem tenSign_step {w : Regs Word} {s : State} (h : BiasedRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 62) : BiasedRep (tenSignStep w) (step halfKind s) := by
  have e : tenSignStep w = tenTestStep w := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hs
    obtain ⟨⟨ha, hG⟩, hc⟩ := h
    obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
    rw [abs_lt] at hy
    have : (bzhi w.c w.g).msb = signTest8 (sar w.c 63) w.g := by
      rw [hc]
      rcases Int.emod_two_eq_zero_or_one s.g with hg | hg <;> by_cases hy' : 0 ≤ s.y
      · rw [msb_small ((even hg).2.2 _), sar_63_high (by omega) (by omega), (even hg).2.1]
      · rw [msb_small ((even hg).2.2 _), sar_63_nonneg (by omega) (by omega), signTest8_zero]
      · rw [(odd hg).1, sar_63_high (by omega) (by omega), (odd hg).2, msb_word]; simp; omega
      · rw [(odd hg).1, sar_63_nonneg (by omega) (by omega), signTest8_zero, msb_word]; simp; omega
    simp only [tenSignStep, tenTestStep, this]
  exact e ▸ tenTest_step h hs hy

/-- STATUS: The same with the exchange read from the sign flag of `bzhi` on the counter. -/
theorem tenSign_run {w : Regs Word} {s : State} (h : BiasedRep w s) (hs : s.Fits (2 ^ 56)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 62) : BiasedRep (Nat.repeat tenSignStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => BiasedRep) (by norm_num) (fun _ _ _ h hs hy => tenSign_step h hs hy)
    h hs n hy

theorem nine_step {E : Int} {w : Regs Word} {s : State} (h : NineRep E w s) (hE : E ≤ 2048)
    (hs : s.Fits (2 ^ 56)) (hy : |s.y| < 2 ^ 50) : NineRep (E + 1) (nineStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, c, c1, c2, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  have m1 : (word (-1)).msb = true := rfl
  have m0 : (word 0).msb = false := rfl
  have m1' : (word 1).msb = false := rfl
  have k : (4097 : Word) = word 4097 := rfl
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, nineStep, NineRep, ScaledRep, ha, hc, hh]
  · rw [(even hg).1 _ (by omega), sar_63_high (by omega) (by omega)]
    rcases (even hg).2.2 (-1) with e | e <;>
    simp only [e, m0, m1', k, xor_word_zero, xor_word_ones, word_xor_one, word_add, word_add_one,
      cmov_false]
    · exact ⟨⟨trivial, by rep_eq⟩, c, by omega, by omega, by word_eq⟩
    · exact ⟨⟨trivial, by rep_eq⟩, c + 1 - 2 * ((2 ^ 63 + 4097 * s.y + 2048 + c) % 2), by omega,
        by omega, by word_eq⟩
  · rw [(even hg).1 _ (by omega), sar_63_nonneg (by omega) (by omega), (even hg).1 _ (by omega)]
    simp only [m0, k, xor_word_zero, word_add, word_add_one, cmov_false]
    exact ⟨⟨trivial, by rep_eq⟩, c, by omega, by omega, by word_eq⟩
  · rw [(odd hg).1, (odd hg).1, sar_63_high (by omega) (by omega)]
    simp only [m1, k, xor_word_ones, word_add, word_add_one, cmov_true]
    exact ⟨⟨trivial, by rep_eq⟩, -c, by omega, by omega, by word_eq⟩
  · rw [(odd hg).1, (odd hg).1, sar_63_nonneg (by omega) (by omega)]
    simp only [m0, k, xor_word_zero, word_add, word_add_one, cmov_false]
    exact ⟨⟨trivial, by rep_eq⟩, c, by omega, by omega, by word_eq⟩

/-- STATUS: `n` repetitions of the nine-instruction step perform `n` half-delta divsteps as long as
the error of the counter, which grows by at most one a step, stays within 2048: from an exact counter,
2049 steps (same ranges of `f` and `g`, `|y| + n ≤ 2^50`). -/
theorem nine_run {E : Int} {w : Regs Word} {s : State} (h : NineRep E w s) (hs : s.Fits (2 ^ 56))
    (n : Nat) (hE : E + n ≤ 2049) (hy : |s.y| + n ≤ 2 ^ 50) :
    NineRep (E + n) (Nat.repeat nineStep n w) (run halfDelta s n) := by
  have := repeat_rep (F := nineStep) (r := halfDelta) (B := 2 ^ 56) (Y := 2 ^ 50)
    (R := fun i w s => E + i ≤ 2049 → NineRep (E + i) w s) (by norm_num)
    (fun i w s h hs hy hi => by
      push_cast at hi ⊢
      rw [← add_assoc]; exact nine_step (h (by omega)) (by omega) hs hy)
    (w := w) (fun _ => by simpa using h) hs n hy
  exact this hE

theorem maskedBzhi_step {w : Regs Word} {s : State} (h : MaskedBzhiRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 56) : MaskedBzhiRep (maskedBzhiStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨ha, hG, c, c1, c2, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  have a1 : ∀ a, word a &&& word 1 = word (a % 2) := word_and_one
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, maskedBzhiStep, MaskedBzhiRep, ha, hc, hh]
  · rw [(even hg).1 _ (by omega), sar_63_neg (by omega) (by omega)]
    rcases (even hg).2.2 (-1) with e | e <;>
    simp only [e, a1, and_word_zero, xor_word_zero, xor_word_ones, word_xor_one, word_add, word_sub]
    · exact ⟨by word_eq, by rep_eq, c, by omega, by omega, by word_eq⟩
    · exact ⟨by word_eq, by rep_eq, c + 1 - 2 * (c % 2), by omega, by omega, by word_eq⟩
  · rw [(even hg).1 _ (by omega), sar_63_nonneg (by omega) (by omega), (even hg).1 _ (by omega)]
    simp only [and_word_zero, xor_word_zero, word_add, word_sub]
    exact ⟨by word_eq, by rep_eq, c, by omega, by omega, by word_eq⟩
  · rw [(odd hg).1, (odd hg).1, sar_63_neg (by omega) (by omega)]
    simp only [and_word_ones, xor_word_ones, word_add, word_sub]
    exact ⟨by word_eq, by rep_eq, 63 - c, by omega, by omega, by word_eq⟩
  · rw [(odd hg).1, (odd hg).1, sar_63_nonneg (by omega) (by omega)]
    simp only [and_word_zero, xor_word_zero, word_add, word_sub]
    exact ⟨by word_eq, by rep_eq, c, by omega, by omega, by word_eq⟩

/-- STATUS: The same for the `bzhi` step without conditional moves (`-64 f`, `128 g + e`, counter
`-64 (y + 1)` with six stray bits), for `|y| + n ≤ 2^56`. -/
theorem maskedBzhi_run {w : Regs Word} {s : State} (h : MaskedBzhiRep w s) (hs : s.Fits (2 ^ 56))
    (n : Nat) (hy : |s.y| + n ≤ 2 ^ 56) :
    MaskedBzhiRep (Nat.repeat maskedBzhiStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => MaskedBzhiRep) (by norm_num)
    (fun _ _ _ h hs hy => maskedBzhi_step h hs hy) h hs n hy

end NistP.Inversion
