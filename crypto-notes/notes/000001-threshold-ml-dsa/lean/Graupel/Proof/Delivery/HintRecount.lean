import Graupel.Proof.Delivery.HintMorePlan
import Graupel.Proof.Delivery.HintRecountBase
/-! # Graupel: the counts behind the larger factor for the hint

The laws of the sums of scores are computed up to 337,000 by repeated squaring, and the claims are read off their
digits. -/
noncomputable section
namespace Graupel.Luck.Hint.More
open Classical Finset
open scoped BigOperators

def downOne : ℕ := ∑ p : Fin 1024, 2 ^ 54 * (2 ^ 129) ^ down p
/-- The bits after the first of 1,534, of 1,488 and of 48, and five doublings. -/
def bitsUp : List Bool := false :: List.replicate 8 true ++ [false]
def bitsDown : List Bool := [false, true, true, true, false, true, false, false, false, false]
def bitsPar : List Bool := [true, false, false, false, false]
def doublings : List Bool := List.replicate 5 false
/-- The laws of 1,534, 1,535 and 1,536 values of up, of 48 and 1,536 values of par, and of 1,488 values of down with 48
of par. -/
def upTwo : ℕ := run 337001 upOne bitsUp upOne
def upLess : ℕ := times 337001 upTwo upOne
def upAll : ℕ := times 337001 upLess upOne
def parFew : ℕ := run 337001 parOne bitsPar parOne
def parAll : ℕ := run 337001 parOne doublings parFew
def mixed : ℕ := times 337001 (run 337001 downOne bitsDown downOne) parFew
/-- A bound on the errors of all these numbers. -/
def loss : ℕ := 2 ^ 30
theorem _root_.Graupel.Luck.Hint.Holds.weaken {Ω : Type} [Fintype Ω] {f : Ω → ℕ} {L n N ε ε' : ℕ} (h : Holds f L n N ε)
    (le : ε ≤ ε') : Holds f L n N ε' := by
  obtain ⟨d, e, lo, gap⟩ := h
  exact ⟨d, e, lo, gap.trans (Nat.cast_le.2 le)⟩
theorem upOne_holds : Holds up 337001 1 upOne 0 := holds_one (by decide +kernel) (by simp)
theorem parOne_holds : Holds par 337001 1 parOne 0 := holds_one (by decide +kernel) (by simp)
theorem downOne_holds : Holds down 337001 1 downOne 0 := holds_one (by decide +kernel) (by simp)
theorem upTwo_holds : Holds up 337001 1534 upTwo (slack 337001 bitsUp 0) := by
  have h := upOne_holds.run bitsUp upOne_holds
  rw [show count bitsUp 1 = 1534 by decide] at h
  unfold upTwo
  exact h
theorem upLess_holds : Holds up 337001 1535 upLess (slack 337001 bitsUp 0 + 0 + 337001) := by
  have h := upTwo_holds.times upOne_holds
  unfold upLess
  exact h
theorem upAll_holds : Holds up 337001 1536 upAll loss := by
  have h := upLess_holds.times upOne_holds
  unfold upAll
  exact h.weaken (by decide)
theorem parFew_holds : Holds par 337001 48 parFew (slack 337001 bitsPar 0) := by
  have h := parOne_holds.run bitsPar parOne_holds
  rw [show count bitsPar 1 = 48 by decide] at h
  unfold parFew
  exact h
theorem parAll_holds : Holds par 337001 1536 parAll loss := by
  have h := parOne_holds.run doublings parFew_holds
  rw [show count doublings 48 = 1536 by decide] at h
  unfold parAll
  exact h.weaken (by decide)
/-- The sum of 1,488 values of down and 48 values of par. -/
def mixSum (d : (Fin 1488 → Fin 1024) × (Fin 48 → Fin 512)) : ℕ := ∑ i, down (d.1 i) + ∑ i, par (d.2 i)
theorem mixed_holds : Holds mixSum 337001 1 mixed loss := by
  have h := downOne_holds.run bitsDown downOne_holds
  rw [show count bitsDown 1 = 1488 by decide] at h
  have h' := h.mixed (g := mixSum) (r := 1) parFew_holds
    (mass_pair (fun d : Fin 1488 → Fin 1024 => ∑ i, down (d i)) fun d : Fin 48 → Fin 512 => ∑ i, par (d i))
  unfold mixed
  exact h'.weaken (by decide)
theorem cdf_mixSum (x : ℕ) : cdf mixSum 1 x = cdfMix x := by
  simp only [cdf, Fin.sum_univ_one]
  exact expect_one fun d => ind (mixSum d ≤ x)

/-- The sums of the first digits of these numbers. -/
def sumTwo : ℕ := total upTwo 337001
def sumLess : ℕ := total upLess 337001
def sumAll : ℕ := total upAll 337001
def sumPar : ℕ := total parAll 337001
def sumMixed : ℕ := total mixed 337001
def cost (d : ℕ) : ℕ := ((122 - d) ^ 2 + 3) / 4
theorem cost_le (d : ℕ) : cost d ≤ 3721 :=
  (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.sub_le 122 d) 2) 3)).trans (by norm_num)
theorem upTo_shift (N all : ℕ) {b x : ℕ} (h : b ≤ x) : upTo N all x = upTo (N >>> (129 * b)) all (x - b) := by
  rw [upTo, upTo, ← Nat.shiftRight_add, ← Nat.mul_add, Nat.add_sub_cancel' h]
theorem above (d d' : ℕ) : 329559 ≤ level - cost d - cost d' + 1 := by
  have l : level = 337000 := rfl
  have := cost_le d
  have := cost_le d'
  omega
/-- The last bound, read off the digits from 329,559 on. -/
theorem pairs : ∀ d < 123, ∀ d' < 123, (upTo (upTwo >>> (129 * 329559)) sumTwo (level - cost d - cost d' + 1 - 329559) + loss) * 10 ^ 24 ≤
    60020 * table.getD d 0 * table.getD d' 0 * 2 ^ 64 := by
  decide +kernel
theorem numbers : 1364 * 2 ^ 64 ≤ 8192 * 10 ^ 4 * sumAll ∧
    bands (upTo upAll sumAll) (upTo mixed sumMixed) loss loss 40 level * 10 ^ 13 ≤ 1528 * 2 ^ 128 ∧
    bands (upTo upAll sumAll) (upTo parAll sumPar) loss loss 40 level * 10 ^ 13 ≤ 3095 * 2 ^ 128 ∧
    bands (upTo upAll sumAll) (upTo mixed sumMixed) loss loss 40 333000 * 10 ^ 13 ≤ 401 * 2 ^ 128 ∧
    (∀ d < 123, (upTo upLess sumLess (level - cost d + 1) + loss) * 10 ^ 12 ≤ table.getD d 0 * 2 ^ 64) ∧
    ∀ d < 123, ∀ d' < 123, (upTo upTwo sumTwo (level - cost d - cost d' + 1) + loss) * 10 ^ 24 ≤
      60020 * table.getD d 0 * table.getD d' 0 * 2 ^ 64 :=
  (fun h : _ ∧ _ ∧ _ ∧ _ ∧ _ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun d hd d' hd' =>
    (congrArg (fun x => (x + loss) * 10 ^ 24) (upTo_shift upTwo sumTwo (above d d'))).trans_le (pairs d hd d' hd')⟩)
    (by decide +kernel)

theorem cost_min (d : ℕ) : ((122 - d) ^ 2 + 3) / 4 = cost (min d 122) := by
  rw [cost, show 122 - min d 122 = 122 - d by omega]
theorem counts : Counts := by
  obtain ⟨n₁, n₂, n₃, -, n₄, n₅⟩ := numbers
  have l : level = 337000 := rfl
  refine ⟨?_, ?_, ?_, fun d => ?_, fun d d' => ?_⟩
  · have h := upAll_holds.le_cdf (x := level) (by omega)
    have n := (Nat.cast_le (α := ℝ)).2 n₁
    rw [show level + 1 = 337001 from rfl, ← sumAll] at h
    generalize sumAll = a at h n
    push_cast at n
    linarith
  · have h := bands_le upAll_holds mixed_holds 40 level (by omega)
    rw [bands_congr (fun _ => upAll_holds.total_eq) (fun _ => mixed_holds.total_eq) _ _ _ _ (by omega), ← sumAll,
      ← sumMixed] at h
    have n := (Nat.cast_le (α := ℝ)).2 n₂
    have e : bothMix level = ∑ j ∈ range (level + 1), mass up 1536 j * cdfMix j := expect_le_mul up 1536 level _
    simp only [cdf_mixSum] at h
    rw [e]
    generalize bands _ _ _ _ 40 level = a at h n
    push_cast at n
    linarith
  · have h := bands_le upAll_holds parAll_holds 40 level (by omega)
    rw [bands_congr (fun _ => upAll_holds.total_eq) (fun _ => parAll_holds.total_eq) _ _ _ _ (by omega), ← sumAll,
      ← sumPar] at h
    have n := (Nat.cast_le (α := ℝ)).2 n₃
    have e : both level = ∑ j ∈ range (level + 1), mass up 1536 j * cdf par 1536 j := expect_le_mul up 1536 level _
    rw [e]
    generalize bands _ _ _ _ 40 level = a at h n
    push_cast at n
    linarith
  · have h := (upLess_holds.weaken (ε' := loss) (by decide)).cdf_le (x := level - cost (min d 122)) (by omega)
    rw [upLess_holds.total_eq (by omega), ← sumLess] at h
    have n := (Nat.cast_le (α := ℝ)).2 (n₄ (min d 122) (by omega))
    rw [slope, cost_min, tabled]
    generalize upTo _ _ _ + _ = a at h n
    generalize table.getD _ 0 = t at n
    push_cast at n
    linarith
  · have h := (upTwo_holds.weaken (ε' := loss) (by decide)).cdf_le (x := level - cost (min d 122) - cost (min d' 122)) (by omega)
    rw [upTwo_holds.total_eq (by omega), ← sumTwo] at h
    have n := (Nat.cast_le (α := ℝ)).2 (n₅ (min d 122) (by omega) (min d' 122) (by omega))
    rw [cost_min, cost_min, tabled, tabled]
    generalize upTo _ _ _ + _ = a at h n
    generalize table.getD (min d 122) 0 = t at n
    generalize table.getD (min d' 122) 0 = t' at n
    push_cast at n
    have : (60020 : ℝ) * (t / 10 ^ 12) * (t' / 10 ^ 12) = 60020 * t * t' / 10 ^ 24 := by ring
    rw [this]
    linarith
/-- The chance of a pair at the level of the first bound. -/
theorem mix_low : bothMix 333000 ≤ 4.01 / 10 ^ 11 := by
  have h := bands_le upAll_holds mixed_holds 40 333000 (by omega)
  rw [bands_congr (fun _ => upAll_holds.total_eq) (fun _ => mixed_holds.total_eq) _ _ _ _ (by omega), ← sumAll,
    ← sumMixed] at h
  have n := (Nat.cast_le (α := ℝ)).2 numbers.2.2.2.1
  have e : bothMix 333000 = ∑ j ∈ range (333000 + 1), mass up 1536 j * cdfMix j := expect_le_mul up 1536 333000 _
  simp only [cdf_mixSum] at h
  rw [e]
  generalize bands _ _ _ _ 40 333000 = a at h n
  generalize ∑ j ∈ range (333000 + 1), mass up 1536 j * cdfMix j = z at h
  push_cast at n
  linarith
end Graupel.Luck.Hint.More
