import Faest.Proof.LevelsBase
import Faest.Proof.IdealForgeSane
import Potluck.Checks.Main
/-! The classical levels exclude a forger: one that finds a key keeps to the budgets of each entry and breaks it. -/
namespace Faest.Witnesses.Levels
open Faest.Levels Prog

def tag : Hiding → Nat
  | .tree => 0 | .mu => 1 | .prp => 2

/-- `Q` lies above the first entry and within the second. -/
abbrev Between (c : Nat × Nat) (Q : Nat) : Prop := 2 ^ c.1 < Q ^ 100 ∧ Q ^ 100 ≤ 2 ^ c.2

/-- Between the two entries of a column, an advantage just below 1 is refused. -/
theorem top (s : ParamSet) : ∀ c ∈ columns.zip s.levels, ∃ Q, 2 ^ 64 < Q ∧ Between c.2 Q ∧
    ¬ s.Levels (tag · = tag c.1.1) Q (2 ^ c.1.2) (1 - (1 / 2) ^ 4096) := by
  intro c hc
  refine ⟨root c.2.2, ?_⟩
  revert c
  unfold ParamSet.Levels; cases s <;> decide +kernel

theorem down {s : ParamSet} {g Q n} {a b : Rat} (h : a ≤ b) (H : s.Levels g Q n b) : s.Levels g Q n a :=
  ⟨fun c hc hn hg => ⟨fun q => by have := (H.1 c hc hn hg).1 q; grind, fun q => by have := (H.1 c hc hn hg).2 q; grind⟩,
    fun q hn => ⟨fun hg => Rat.le_trans h ((H.2 q hn).1 hg), fun hg => Rat.le_trans h ((H.2 q hn).2 hg)⟩⟩

theorem found (s T b) {a : Rat} (h : 1 - (1 - (faest s T b).pAdm) ^ 2 ^ 32 ≤ a) : 1 - (1 / 2) ^ 4096 ≤ a := by
  have := (signFails s T b).2.1
  generalize ((1 : Rat) / 2) ^ 4096 = x at *
  generalize (1 - (faest s T b).pAdm) ^ 2 ^ 32 = y at *
  grind

/-- Without hypotheses, no second entry holds in the games of `Concrete`. -/
theorem concrete_needs (s T b det) (hT : (faest s T b).TablesOK) : let C := faest s T b
    ∀ c ∈ columns.zip s.levels, let n := 2 ^ c.1.2
      ∃ Q A, Between c.2 Q ∧ C.WBounded A (fun _ => Q) n ∧
        ¬ s.Levels (tag · = tag c.1.1) Q n (C.advEUFWire det A) ∧ ¬ s.Levels (tag · = tag c.1.1) Q n (C.advSUFWire det A) := by
  intro C c hc n
  obtain ⟨A, q, hA, hq, e, u⟩ := winnable s T b det hT
  obtain ⟨Q, big, mid, no⟩ := top s c hc
  exact ⟨Q, A, mid, fun pk => ⟨fun t => ((hA pk).1 t).mono (Nat.le_trans (hq t) (show 2 ^ 32 ≤ Q by omega)), (hA pk).2.mono (Nat.zero_le _)⟩,
    fun h => no (down (found s T b e) h), fun h => no (down (found s T b u) h)⟩

/-- The same in the game of `LevelsIdeal`. -/
theorem ideal_needs (s T b det strong) (hT : (faest s T b).TablesOK) : let C := faest s T b
    ∀ c ∈ columns.zip s.levels, let n := 2 ^ c.1.2
      ∃ Q A, Between c.2 Q ∧ C.IBounded A Q n Q ∧ ¬ s.Levels (tag · = tag c.1.1) Q n (C.advIdeal det strong A) := by
  intro C c hc n
  obtain ⟨A, hA, e⟩ := (forgeryIdealSane s T b hT det strong).1
  obtain ⟨Q, big, mid, no⟩ := top s c hc
  have w : (faest s T b).W ≤ 2 ^ 64 := by
    show (faest s (T0 _) false).W ≤ _
    clear no mid big Q e hA A n hc c C hT T; cases s <;> decide +kernel
  exact ⟨Q, A, mid, fun pk => ⟨fun g => AtMost.mono ((hA pk).1 g) (by omega), AtMost.mono (hA pk).2.1 (Nat.zero_le _),
    AtMost.mono (hA pk).2.2 (by omega)⟩, fun h => no (down (found s T b e) h)⟩

/-- The same in the game of `PreConcrete`. -/
theorem pre_needs (s T b strong) (hT : (faest s T b).TablesOK) : let C := faest s T b
    ∀ c ∈ columns.zip s.levels, let n := 2 ^ c.1.2
      ∃ Q A, Between c.2 Q ∧ C.PreBounded A (fun _ => Q) 0 n ∧ ¬ s.Levels (tag · = tag c.1.1) Q n (probROM (C.preGame strong A)) := by
  intro C c hc n
  obtain ⟨A, hA, e⟩ := (Checks.gamesWinnable strong).1 s T b hT
  obtain ⟨Q, big, mid, no⟩ := top s c hc
  exact ⟨Q, A, mid, fun pk => ⟨fun t => ((hA pk).1 t).mono (show 2 ^ 32 ≤ Q by omega), (hA pk).2.1, (hA pk).2.2.mono (Nat.zero_le _)⟩,
    fun h => no (down e h)⟩

end Faest.Witnesses.Levels
