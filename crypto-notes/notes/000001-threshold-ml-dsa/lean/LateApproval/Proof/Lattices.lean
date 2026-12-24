import LateApproval.Statement.Quantum
import LateApproval.Proof.Figures

/-! # Many keys and quantum calls end in the lattice problems -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Common.Ladder Finset Keys

theorem keyedLattices (h₀ : UnforgeableKeyed) : KeyedLattices := by
  intro G s ν A h m ok a b
  refine (h₀ G s ν A h m ok a b).1.trans (sum_le_sum fun g _ => ?_)
  have q : (s g).tries ≤ 2 ^ 65 := by have := ok g; revert this; cases s g <;> exact fun x => x.2.2.2
  have := toLattices _ 0 (s g).row (s g).tries (h + 544 * m) m (forger m (s g) ((door (s g)).shut (atKey s g A)))
    ⟨(zero_add _).ge, fun x => (figures.2.1 _ _ _ _ x _ q ENNReal.toReal_nonneg).trans (zero_add _).ge⟩
  simpa using this.1
theorem quantumLattices (h₀ : QuantumNumbers) : QuantumLattices := by
  intro s ν F q d h m W a ok caps sends hq hd hh hm B
  have k := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 B).1 Ladder.Main.worlds.1.1
  refine (h₀ s ν F q d h m W a ok caps sends hq hd hh hm).trans ?_
  unfold numbersAt advantage
  gcongr

end LateApproval
