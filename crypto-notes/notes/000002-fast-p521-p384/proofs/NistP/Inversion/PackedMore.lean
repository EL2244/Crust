import NistP.Inversion.PackedPublic
import NistP.Inversion.PackedMoreDefs

/-!
# Further word programs for divsteps
-/
namespace NistP.Inversion

local macro "word_eq" : tactic => `(tactic| first | exact True.intro | rfl | (apply word_congr; omega))
local macro "rep_eq" : tactic => `(tactic| first | word_eq | (left; word_eq) | (right; word_eq))

theorem bzhi_congr {w : Nat} (x : BitVec w) {i j : Int} (h : i % 256 = j % 256) :
    bzhi x (word i) = bzhi x (word j) := by
  have := index_word i; have := index_word j
  have e : (word i).toNat % 256 = (word j).toNat % 256 := by omega
  unfold bzhi; rw [e]

/-- STATUS: The first step of a group may take its index word and the halved word separately: any index
word whose low byte is that of `128 g` or `128 g + 1` will do
(odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`, `|y| < 2^62`). -/
theorem tenSplit_step {s : State} {i : Int} (hi : i % 256 = 128 * s.g % 256 ∨ i % 256 = 128 * s.g % 256 + 1)
    (hs : s.Fits (2 ^ 56)) (hy : |s.y| < 2 ^ 62) :
    TenRep (tenStepSplit (word (64 * s.f)) (word i) (word (64 * s.g)) (word s.y)) (step halfKind s) := by
  obtain ⟨-, -, -, h3, h4⟩ := id hs
  rcases hi with hi | hi
  · have := ten_step (w := ⟨word (64 * s.f), word (128 * s.g), word s.y⟩) ⟨⟨rfl, .inl rfl⟩, rfl⟩ hs hy
    simp only [tenStep, (scaled_facts (.inl rfl) h3 h4).1] at this
    simpa only [tenStepSplit, bzhi_congr _ hi] using this
  · have := ten_step (w := ⟨word (64 * s.f), word (128 * s.g + 1), word s.y⟩) ⟨⟨rfl, .inr rfl⟩, rfl⟩ hs hy
    simp only [tenStep, (scaled_facts (.inr rfl) h3 h4).1] at this
    simpa only [tenStepSplit, bzhi_congr _ (show i % 256 = (128 * s.g + 1) % 256 by omega)] using this

theorem doubledSign_step {w : Regs Word} {s : State} (h : DoubledRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 61) : DoubledRep (doubledSignStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Int, 0 ≤ c ∧ c ≤ 1 ∧ w.c = word (2 ^ 63 + 2 * s.y + c) := by
    rcases hc with h | h
    exacts [⟨0, le_rfl, by norm_num, by simpa using h⟩, ⟨1, by norm_num, le_rfl, h⟩]
  have k1 : (1 : Word) - word (2 ^ 63 + 2 * s.y + c) = word (1 - (2 ^ 63 + 2 * s.y + c)) := word_sub 1 _
  have k2 : ∀ a, word a + 2 = word (a + 2) := fun a => word_add a 2
  have mp : 0 ≤ s.y → (word (2 ^ 63 + 2 * s.y + c)).msb = true := by
    intro h; rw [msb_word]; simp; omega
  have mn : s.y < 0 → (word (2 ^ 63 + 2 * s.y + c)).msb = false := by
    intro h; rw [msb_word]; simp; omega
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, doubledSignStep, DoubledRep, ScaledRep, ha, hc, hh, k1, k2] <;>
  (first
    | rw [(even hg).1 (64 * s.f) (by omega), msb_small ((even hg).2.2 _)]
    | (rw [(odd hg).1, (odd hg).1]; first | rw [mp hy'] | rw [mn hy'])) <;>
  (first | rw [sar_63_high (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]) <;>
  simp only [xor_word_zero, xor_word_ones, word_add, word_add_one, cmov_true, cmov_false] <;>
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  all_goals refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

theorem doubledMask_step {w : Regs Word} {s : State} (h : DoubledRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 61) : DoubledRep (doubledMaskStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Int, 0 ≤ c ∧ c ≤ 1 ∧ w.c = word (2 ^ 63 + 2 * s.y + c) := by
    rcases hc with h | h
    exacts [⟨0, le_rfl, by norm_num, by simpa using h⟩, ⟨1, by norm_num, le_rfl, h⟩]
  have k2 : ∀ a, word a + 2 = word (a + 2) := fun a => word_add a 2
  have m1 : (word (-1)).msb = true := rfl
  have m0 : (word 0).msb = false := rfl
  have m1' : (word 1).msb = false := rfl
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, doubledMaskStep, DoubledRep, ScaledRep, ha, hc, hh] <;>
  (first | rw [sar_63_high (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)])
  · rw [(even hg).1 (64 * s.f) (by omega)]
    rcases (even hg).2.2 (-1) with e | e <;>
    simp only [e, m0, m1', k2, xor_word_zero, xor_word_ones, word_xor_one, word_add, word_add_one,
      cmov_false] <;>
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    all_goals refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq
  all_goals
    first
      | rw [(even hg).1 (64 * s.f) (by omega), (even hg).1 0 (by omega)]
      | rw [(odd hg).1, (odd hg).1]
    simp only [m0, m1, k2, xor_word_zero, xor_word_ones, word_add, word_add_one, cmov_false, cmov_true]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    all_goals refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

/-- STATUS: The two steps on the counter `2^63 + 2 y + ρ` (ten and nine instructions), in any order
chosen by `pick`, perform half-delta divsteps
(odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`, `|y| + n ≤ 2^61`). -/
theorem doubled_run (pick : Nat → Bool) {w : Regs Word} {s : State} (h : DoubledRep w s)
    (hs : s.Fits (2 ^ 56)) (n : Nat) (hy : |s.y| + n ≤ 2 ^ 61) :
    DoubledRep (Nat.rec w (fun i w => if pick i then doubledSignStep w else doubledMaskStep w) n)
      (run halfDelta s n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    push_cast at hy
    have := run_y_abs_le halfDelta s n
    have hf := hs.run (by norm_num) halfDelta n
    show DoubledRep (if pick n then _ else _) _
    split_ifs
    · exact doubledSign_step (ih (by omega)) hf (by omega)
    · exact doubledMask_step (ih (by omega)) hf (by omega)

theorem slt_word {a b : Int} (a1 : -2 ^ 63 ≤ a) (a2 : a < 2 ^ 63) (b1 : -2 ^ 63 ≤ b) (b2 : b < 2 ^ 63) :
    (word a).slt (word b) = decide (a < b) := by
  rw [BitVec.slt, word_toInt a1 a2, word_toInt b1 b2]

theorem fourfold_step {w : Regs Word} {s : State} (h : FourfoldRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 60) : FourfoldRep (fourfoldStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  have k1 : ∀ a, (4 : Word) - word a = word (4 - a) := fun a => word_sub 4 a
  have k2 : ∀ a, word a + 4 = word (a + 4) := fun a => word_add a 4
  have z : BitVec.slt (0 : Word) (word 0) = false := rfl
  have lt : BitVec.slt (0 : Word) (word (4 * s.y + 2)) = decide (0 < 4 * s.y + 2) :=
    slt_word (a := 0) (by omega) (by omega) (by omega) (by omega)
  have mp : 0 ≤ s.y → decide (0 < 4 * s.y + 2) = true := by intro h; simp; omega
  have mn : s.y < 0 → decide (0 < 4 * s.y + 2) = false := by intro h; simp; omega
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, fourfoldStep, FourfoldRep, ScaledRep, ha, hc, hh, k1, k2] <;>
  (first
    | rw [(even hg).1 (64 * s.f) (by omega), (even hg).1 (4 * s.y + 2) (by omega), z]
    | (rw [(odd hg).1, (odd hg).1, lt]; first | rw [mp hy'] | rw [mn hy'])) <;>
  (first | rw [sar_63_neg (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]) <;>
  simp only [xor_word_zero, xor_word_ones, word_sub, cmov_true, cmov_false] <;>
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

/-- STATUS: The step on the counter `4 y + 2` performs half-delta divsteps
(odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`, `|y| + n ≤ 2^60`). -/
theorem fourfold_run {w : Regs Word} {s : State} (h : FourfoldRep w s) (hs : s.Fits (2 ^ 56)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 60) : FourfoldRep (Nat.repeat fourfoldStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => FourfoldRep) (by norm_num) (fun _ _ _ h hs hy => fourfold_step h hs hy)
    h hs n hy

/-! ### The clamped counter -/

/-- STATUS: For steps whose exchange maps `y` to `-y` (half-delta and public-sign kinds):
while the margin `m` is positive, a step with the short counter makes the same move as the
step with the true counter (same numbers, same matrix), and the margin shrinks by the increment. -/
theorem Shadow.step {m d y Y : Int} (h : Shadow m d y Y) (hm : 0 < m) (k : Kind) (hk : k.off = false)
    (f g : Int) :
    (step k ⟨y, f, g⟩).f = (step k ⟨Y, f, g⟩).f ∧ (step k ⟨y, f, g⟩).g = (step k ⟨Y, f, g⟩).g ∧
    stepMat k ⟨y, f, g⟩ = stepMat k ⟨Y, f, g⟩ ∧
    Shadow (m - bit k.inc) d (step k ⟨y, f, g⟩).y (step k ⟨Y, f, g⟩).y ∧
    |(step k ⟨y, f, g⟩).y| ≤ |y| + bit k.inc := by
  have hs : 0 ≤ y ↔ 0 ≤ Y := by unfold Shadow at h; omega
  have hb := bit_cases k.inc
  have b0 : bit false = 0 := rfl
  unfold Shadow at h ⊢
  simp only [Inversion.step, stepMat, ← hs, hk, b0, Int.abs_eq_natAbs]
  split_ifs <;> simp only [true_and] <;> omega

/-- STATUS: The clamp restores the margin (from any positive one; `0 ≤ L < 2^62`, true counter below
`2^62` in size): afterwards the short counter lies in `[-L-1, L]`, and it and
the rest still stand for the true counter with margin `L`. -/
theorem clamp_shadow {L m d y Y : Int} (h : Shadow m d y Y) (hm : 0 < m) (hL : 0 ≤ L) (hL' : L < 2 ^ 62)
    (hY : |Y| < 2 ^ 62) :
    ∃ y' d', clamp (word L) (word y) (word d) = (word y', word d') ∧ Shadow L d' y' Y ∧
      -L - 1 ≤ y' ∧ y' ≤ L := by
  rw [abs_lt] at hY
  unfold Shadow at h ⊢
  by_cases hy : 0 ≤ y
  · simp only [clamp, sar_63_nonneg hy (by omega), xor_word_zero, word_add]
    rw [slt_word (by omega) (by omega) (by omega) (by omega)]
    by_cases hl : y + d < L <;> simp only [hl, decide_true, decide_false, cmov_true, cmov_false, word_sub]
    · exact ⟨_, _, rfl, by omega⟩
    · exact ⟨_, _, rfl, by omega⟩
  · simp only [clamp, sar_63_neg (a := y) (by omega) (by omega), xor_word_ones, word_add]
    rw [slt_word (by omega) (by omega) (by omega) (by omega)]
    by_cases hl : -y - 1 + d < L <;>
      simp only [hl, decide_true, decide_false, cmov_true, cmov_false, word_sub, xor_word_ones]
    · exact ⟨_, _, rfl, by omega⟩
    · exact ⟨_, _, rfl, by omega⟩

/-- The number of increments among the first `n` steps of a rule. -/
def Rule.incs (r : Rule) : Nat → Int
  | 0 => 0
  | n + 1 => r.incs n + bit (r n).inc

theorem Rule.incs_mono (r : Rule) (n : Nat) : r.incs n ≤ r.incs (n + 1) := by
  have := bit_cases (r n).inc; simp only [Rule.incs]; omega

/-- STATUS: For rules whose exchanges map `y` to `-y`,
a run with the short counter equals the run with the true counter as long as the number of
increments stays below the margin; the short counter grows by at most that number. -/
theorem Shadow.run {m d y Y : Int} (h : Shadow m d y Y) (r : Rule) (hr : ∀ k, (r k).off = false)
    (f g : Int) (n : Nat) (hn : r.incs n < m) :
    (run r ⟨y, f, g⟩ n).f = (run r ⟨Y, f, g⟩ n).f ∧ (run r ⟨y, f, g⟩ n).g = (run r ⟨Y, f, g⟩ n).g ∧
    mat r ⟨y, f, g⟩ n = mat r ⟨Y, f, g⟩ n ∧
    Shadow (m - r.incs n) d (run r ⟨y, f, g⟩ n).y (run r ⟨Y, f, g⟩ n).y ∧
    |(run r ⟨y, f, g⟩ n).y| ≤ |y| + r.incs n := by
  induction n with
  | zero => simpa [Rule.incs] using h
  | succ n ih =>
    have := r.incs_mono n
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
    have := i4.step (by omega) (r n) (hr n) (Inversion.run r ⟨y, f, g⟩ n).f (Inversion.run r ⟨y, f, g⟩ n).g
    have e : (⟨(Inversion.run r ⟨Y, f, g⟩ n).y, (Inversion.run r ⟨y, f, g⟩ n).f,
        (Inversion.run r ⟨y, f, g⟩ n).g⟩ : State) = Inversion.run r ⟨Y, f, g⟩ n := by rw [i1, i2]
    rw [e] at this
    obtain ⟨j1, j2, j3, j4, j5⟩ := this
    refine ⟨j1, j2, by rw [mat_succ, mat_succ, i3]; exact congrArg (fun M : Mat => M.mul _) j3, ?_, ?_⟩
    · rw [Rule.incs, ← sub_sub]; exact j4
    · simp only [Rule.incs]; exact j5.trans (by omega)

theorem periodThree_incs (m : Nat) : periodThree.incs (3 * m) = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have a : periodThree (3 * m) = publicKind false false := by simp [periodThree]
    have b : periodThree (3 * m + 1) = publicKind false true := by simp [periodThree]
    have c : periodThree (3 * m + 1 + 1) = publicKind true true := by
      simp [periodThree, Nat.add_assoc]
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
    simp only [Rule.incs, ih, a, b, c, publicKind, bit]; push_cast; simp; ring

/-- STATUS: After a clamp at `L`, `m` blocks of three steps on words with the byte counter compute the
numbers of the run with the true counter `Y`, and the byte still stands for the true counter with a
positive margin, if `2 m < L` and `L + 1 + 2 m ≤ 127` (odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`). -/
theorem clamped_threeSteps {L d y Y f g : Int} (h : Shadow L d y Y) (hy : -L - 1 ≤ y ∧ y ≤ L)
    (hs : State.Fits (2 ^ 56) ⟨Y, f, g⟩) (m : Nat) (h1 : 2 * m < L) (h2 : L + 1 + 2 * m ≤ 127) :
    ∃ y', Nat.repeat (threeSteps byteCounter) m (publicRegs byteCounter ⟨y, f, g⟩) =
        publicRegs byteCounter ⟨y', (run periodThree ⟨Y, f, g⟩ (3 * m)).f,
          (run periodThree ⟨Y, f, g⟩ (3 * m)).g⟩ ∧
      Shadow (L - 2 * m) d y' (run periodThree ⟨Y, f, g⟩ (3 * m)).y := by
  have ho : ∀ k, (periodThree k).off = false := fun k => by unfold periodThree; split <;> rfl
  obtain ⟨a, b, -, c, -⟩ := h.run periodThree ho f g (3 * m) (by rw [periodThree_incs]; exact h1)
  rw [periodThree_incs] at c
  have hy' : |y| ≤ L + 1 := by rw [abs_le]; omega
  refine ⟨_, ?_, c⟩
  rw [threeSteps_run byteCounter_works (s := ⟨y, f, g⟩) hs m (by simp only; omega), ← a, ← b]

-- A pass of 51 steps of the rule of period three has 34 increments: with the clamp at 63 the short
-- counter stays within 64 + 34 = 98, inside a signed byte (`L = 63`, `m = 17` above).
example : periodThree.incs 51 = 34 := by decide

end NistP.Inversion
