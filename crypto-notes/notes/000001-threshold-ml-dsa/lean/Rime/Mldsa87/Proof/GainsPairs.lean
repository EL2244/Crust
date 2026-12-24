import Rime.Mldsa87.Proof.GainsPairsSpec
import Rime.Mldsa87.Proof.ToolLookTop
noncomputable section
namespace Rime
open Common

theorem meetsPaired_of (rule : Quantum.CollidePairs) : MeetsPaired := by
  refine ⟨rule, fun I Q α R o A q d h c k n => ?_, fun q d h k n μ hμ => le_min ((meetsLooks.2.2 q d h k n).2 μ hμ) (by positivity)⟩
  have old := (meetsLooks.2.1 I Q α R o A q d h c).1 k n
  obtain ⟨e, caps⟩ := Quantum.allClaims'''.1.2.2.2.2.1 _ _ _ _ A o 1 q d h
  refine ⟨fun μ hμ => ?_, old.2⟩
  obtain ⟨a, b, u, f⟩ := old.1 μ hμ
  refine ⟨a, b, fun W X T Y ω ν g H s fit => le_min (u W X T Y ω ν g H s fit) ?_, f⟩
  have := rule _ _ _ _ _ 1 q d h (caps c) k n μ hμ
  rw [e] at this
  refine (this W X T Y ω ν g H s fit).trans_eq ?_
  simp only [Nat.cast_one, mul_one]; ring_nf
end Rime
