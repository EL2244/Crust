import Quantum.Lift.Statement.Gains
import Common.Hops.Proof.PassMeets
import Quantum.Proof.LooksTop
import Quantum.Hybrid.Proof.Rule
/-! # The gains of classical and quantum adversaries -/
namespace Quantum.Lifting
open Common
theorem sharp_bounds {I Q α : Type} {R : Q → Type} {o} {A : Attacker I Q R α} {q d h} (c : A.Caps o 1 q d h) :
    (sharp q d h).Bounds o A.shadow := by
  intro k n
  obtain ⟨u, v⟩ := (Hop.Pass.meets I Q α R o).2 A q d h c k n
  refine ⟨fun μ hμ => ⟨(u μ hμ).1, (u μ hμ).2.1, ?_, (u μ hμ).2.2.2⟩, v⟩
  obtain ⟨e, caps⟩ := framed_holds _ _ _ _ A o 1 q d h
  rw [← e]
  have a := looks_rules.1 _ _ _ _ _ 1 q d h (caps c) k n μ hμ
  have b := Common.Walk.collideHybrid _ _ _ _ _ 1 q d h (caps c) k n μ hμ
  simp only [Nat.cast_one, mul_one] at a b
  exact fun W X T Y ω ν f H s fits => le_min (a W X T Y ω ν f H s fits) (b W X T Y ω ν f H s fits)
theorem bothWays : BothWays := fun I Q α R o _ all =>
  ⟨fun A q c => all _ _ ((Hop.Pass.meets I Q α R o).1 A q c),
    fun A q d h c => ⟨all _ _ ((Hop.Pass.meets I Q α R o).2 A q d h c), all _ _ (sharp_bounds c)⟩⟩
end Quantum.Lifting
