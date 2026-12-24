import Quantum.Witness.RangeDepthClaims
import Quantum.Witness.Range
import Common.Oracle
import Common.Prog
/-! # The witness and the controls for the rule SmallRange with depth -/
noncomputable section
namespace Quantum.Deep.Toying
open Classical Common Range.Wit
theorem cards : Fintype.card (ZMod 16384) = 16384 ∧ Fintype.card (ZMod 2) = 2 := ⟨ZMod.card _, ZMod.card _⟩
/-- A player with unequal chances fails the bound 0 under the relay through. -/
theorem fails {o : Probe Bool → Bool} {A : Toy} {n : ℕ} (h : ∀ x, o x → ∃ y, x = .ask y)
    (own : Law.Calls (fun x => true && !o x) (A.shadow ()) n) (lt : toyChance A false < toyChance A true) :
    ¬ SmallRange.Resists o (A.shadow ()) 1 n 16384 0 0 := fun r => by
  have := (r Bool Unit (ZMod 16384) (fun _ => ZMod 2) (fun _ => ()) (through _) cards.1.ge
    (fits_through (fun x hx => by obtain ⟨y, rfl⟩ := h x hx; rfl) own)).1
  rw [run_through, Near, add_zero, add_zero] at this
  exact absurd (Real.sqrt_lt_sqrt ENNReal.toReal_nonneg lt) (not_lt.2 this)
theorem small : 2 * Real.pi * √(3 * (2 * 1 * 1 * 1 + 0) / 16384) * (2 * 1 * 1 * √(1 * 1) + 0) < 1 / 4 := by
  have h : √(3 * (2 * 1 * 1 * 1 + 0) / 16384 : ℝ) ≤ 0.0192 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have := mul_le_mul Real.pi_lt_d2.le h (Real.sqrt_nonneg _) (by norm_num)
  rw [mul_one (1 : ℝ), Real.sqrt_one]
  nlinarith
theorem lives : Lives := by
  have c := both_chances (Y := ZMod 16384) (Z := ZMod 2)
  rw [cards.1, cards.2] at c
  have c0 : toyChance both false = 1 / 2 + 1 / 2 ^ 16 := c.1.trans (by norm_num)
  have c1 : toyChance both true = 1 / 2 + 1 / 2 ^ 15 := c.2.trans (by norm_num)
  refine ⟨both, _, both_usual, c0, c1, fun b => ?_, fails (by rintro (_ | _) <;> simp) ?_ (by rw [c0, c1]; norm_num)⟩
  · have : √(toyChance both b + 0) ≤ 3 / 4 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by cases b <;> simp only [c0, c1] <;> norm_num⟩
    linarith [small]
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩⟩
theorem looks_lt : toyChance looks false < toyChance looks true := by
  have c := looks_chances (Y := ZMod 16384) (Z := ZMod 2)
  rw [cards.1, cards.2] at c
  exact c.1.trans_lt (lt_of_lt_of_eq (by norm_num) c.2.symm)
theorem needsCalls : NeedsCalls := ⟨looks, ⟨mass_start, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩⟩⟩,
  fails (by rintro (_ | _) <;> simp) ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩⟩ looks_lt⟩
theorem needsOwn : NeedsOwn := ⟨looks, ⟨mass_start, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩⟩⟩,
  fails nofun (looks_calls _) looks_lt⟩
end Quantum.Deep.Toying
namespace Quantum.Deep
theorem witnesses : Lives ∧ NeedsCalls ∧ NeedsOwn := ⟨Toying.lives, Toying.needsCalls, Toying.needsOwn⟩
end Quantum.Deep
