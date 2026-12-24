import Graupel.Statement.Corollaries
/-! # Graupel: how far the counts, the later moment and the claim reach -/
noncomputable section
namespace Graupel.Pins
open Classical Finset Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- A message to a party is no call of an oracle, and a call is no message. -/
theorem counts_name (i run x y out) :
    Bounded F T N (fun _ => .ask (.step i run x) fun _ => .ask (.oracle y) fun _ => .ask (.step i run x) fun _ => .ret out) 1 2 :=
  fun _ => ⟨⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨Nat.le_succ _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
/-- A last round for no attempt does not make a message count as signed. -/
theorem no_attempt_unsigned (w : Log (scheme F T N)) (view openers c r) : ¬ Finished F T N w (view, openers, fun _ => none) c r :=
  fun h => by simpa using h.1
/-- The claim holds its bound at 128 parties, at each threshold and for `T - 1` corrupt parties, at both moments, and the factor on the term for
MLWE and SelfTargetMSIS is under 2.4. -/
theorem claim_reaches (h : FromLweAndLattices) (moment) (C : Finset Party) (hT : T ≤ 128) (hC : #C + 1 = T) (ε) (A : Adversary F T 128) (qH M)
    (h0 : 0 ≤ ε) (hE : E.Correct ε) (hA : Bounded F T 128 A qH M) : ∃ k ≤ (2.4 : ℝ),
    forge F T 128 moment C A ≤ bound (calls qH M) ε (advPrf F T 128 C A moment + advCollision F T 128 C A)
      (staying F T 128 C A moment + advLwe ((telling F T 128 C moment).run A ())) (k * advLattices ((forging F T 128 C moment).run A)) := by
  refine ⟨factor moment, ?_, h moment E F T 128 C ε A qH M hT le_rfl (by omega) h0 hE hA⟩
  cases moment
  · norm_num [factor]
  · have : (2 : ℝ) ^ (1.21 : ℝ) ≤ 2 ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    refine this.trans (le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
end Graupel.Pins
