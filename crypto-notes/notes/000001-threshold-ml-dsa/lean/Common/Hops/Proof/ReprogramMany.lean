import Common.Hops.Proof.ReprogramManyLaw
import Common.OracleGames.Witness.Rule
/-! # The rule ReprogramMany holds for programs with q calls, with a witness and controls

probe calls the oracle at false, sets a list of two points, calls again at false and says whether the two values agree.
Under the relay through it meets the premises of the rule with a gap of 1/2, and each count of Counted is needed. -/
noncomputable section
namespace Common.ReprogramMany
open Classical Function
open scoped ENNReal

theorem counted : Counted := by
  intro Q R o p q k n m ε hε h X S Y _ _ W fits sets
  have b := gap_le _ (k * q + n) m ε hε (relayed.1 _ _ _ _ _ _ _ _ _ _ _ _ _ fits h) sets
  push_cast at b
  exact ⟨chains.1 _ _ _ (by linarith [(abs_le.1 b).2]), chains.1 _ _ _ (by linarith [(abs_le.1 b).1])⟩

def probe : Player Bool Unit Bool Bool := .ask (.ask false) fun y => .ask (.set (PMF.pure ([true, false], ()))) fun _ =>
  .ask (.ask false) fun y' => .ret (y == y')
/-- probe meets the premises with two calls, one set and ε = 1, and its two worlds differ by 1/2. -/
def Witness : Prop := (through _).Fits (· matches .ask _) (· matches .ask _) (· matches .ask _) probe 1 0 ∧
  Law.Calls (· matches .ask _) probe 2 ∧ Sets 1 probe 1 ∧ chance false probe = 1 ∧ chance true probe = 1 / 2
/-- The rule fails at the bound 0, and probe breaks the premise on sets with no set or with a smaller ε. -/
def Controls : Prop := ¬ Resists (· matches .ask _) probe 1 0 1 1 0 0 ∧ ¬ Sets 1 probe 0 ∧ ¬ Sets (.ofReal (1 / 8)) probe 1

theorem probe_false : law false probe (fun _ => none) = .pure true := by
  simp [probe, law]
theorem probe_true : law true probe (fun _ => none) true = 1 / 2 := by
  simp [probe, law, unif, PMF.bind_apply, tsum_fintype]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
theorem witness : Witness := by
  refine ⟨fits_through (fun _ h => h) (by simp [probe, Law.Calls]), by simp [probe, Law.Calls], ?_, ?_, ?_⟩
  · exact fun _ => ⟨Nat.one_pos, fun _ => PMF.coe_le_one _ _, fun _ _ _ => trivial⟩
  · simp [chance, probe_false]
  · simp [chance, probe_true]
theorem controls : Controls := by
  refine ⟨fun h => ?_, fun h => absurd (h false).1 (lt_irrefl 0), fun h => ?_⟩
  · have := h Bool Unit Bool (through _) (fits_through (by rintro (_ | _) <;> simp) (by simp [probe, Law.Calls]))
    rw [run_through] at this
    have a := (this (by simpa using witness.2.2.1)).1
    rw [witness.2.2.2.1, witness.2.2.2.2, Near, add_zero, add_zero, Real.sqrt_le_sqrt_iff (by norm_num)] at a
    norm_num at a
  · have := (h false).2.1 false
    rw [PMF.pure_map] at this
    simp only [List.mem_cons, or_true, true_or, PMF.pure_apply_self] at this
    exact absurd this (by rw [not_le, ENNReal.ofReal_lt_one]; norm_num)
end Common.ReprogramMany
