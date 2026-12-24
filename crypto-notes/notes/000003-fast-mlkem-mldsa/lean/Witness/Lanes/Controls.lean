import Proof.Lanes.Command
import Proof.Routine.Sound
/-! # A claim that holds, and two variants that do not -/
namespace PQ.Lanes.Controls
open Isa

/-- Montgomery multiplication by 17 on the low 16 bits of a word, with the constant 2226 = 17 · 2^16 mod q. -/
def times : Fn := ⟨1,
  [.op (.sext 16) (.n 0) (.c 0) (.c 0), .op .mul (.n 1) (.c 2226) (.c 0), .op .mul (.n 1) (.c 65202) (.c 0),
   .op (.sext 16) (.n 3) (.c 0) (.c 0), .op .mul (.n 4) (.c 3329) (.c 0),
   .cat [⟨.n 2, 16, 16⟩], .cat [⟨.n 5, 16, 16⟩], .op .sub (.n 6) (.n 7) (.c 0)], [.n 8]⟩

def claim (factor bound : Int) : Claim where
  q := 3329
  free := 1
  small := []
  lines := []
  words := [⟨1, 16, true, -4000, 4000⟩]
  pre := [.is ⟨0, 0, 16, true⟩ 0]
  post := [.cong ⟨0, 0, 16, true⟩ ⟨0, [(factor, 0)]⟩, .range ⟨0, 0, 16, true⟩ (-bound) bound]

lanes good times (claim 17 1801)

theorem premise (factor bound : Int) : (claim factor bound).Pre (fun _ => 100) [100] := by
  refine ⟨fun _ _ h => by simp [claim] at h, ⟨fun j t hj ht => ?_, trivial⟩, fun p hp => ?_, nofun⟩
  · obtain rfl : j = 0 := by simpa [claim] using hj
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by simp only at ht; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · obtain rfl := List.mem_singleton.1 hp; rfl

theorem wrong_factor : ¬ (claim 18 1801).Met times := fun h =>
  absurd ((h noCalls _ _ (premise ..)).2 _ (List.mem_cons_self ..)) (by unfold Fact.Holds; decide +kernel)

theorem wrong_bound : ¬ (claim 17 1000).Met times := fun h =>
  absurd ((h noCalls _ _ (premise ..)).2 (.range ⟨0, 0, 16, true⟩ (-1000) 1000) (by simp [claim])) (by unfold Fact.Holds; decide +kernel)

end PQ.Lanes.Controls
