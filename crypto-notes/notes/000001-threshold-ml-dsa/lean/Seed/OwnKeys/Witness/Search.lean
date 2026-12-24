import Seed.OwnKeys.Statement.Search
/-! # The search game can be won against a KEM that always fails -/
noncomputable section
namespace Seed.OwnKeys.Search.Witness
open Classical Common

abbrev B := ZMod 2
/-- Decapsulation never gives the key. -/
def failing : Kem Unit B Unit Unit Unit B := ⟨fun _ => ((), ()), fun _ _ => ((), 0), fun _ _ => 1⟩
/-- Commits to the digest of one release and names that release. -/
def honest : Prog (Call 1 Unit B) (Call.Reply Unit) (Fin 1 × B × Unit) :=
  .ask (.announce (0, 0)) fun a => .ask (.commit fun _ => a) fun _ => .ret (0, 0, ())
theorem won : win failing honest = 1 := by
  unfold win chance
  simp [honest, lawWith, failing, PMF.pure_map, PMF.bind_const]
/-- Control: with no commit there is no win. -/
theorem uncommitted : win failing (.ret (0, 0, ()) : Prog (Call 1 Unit B) (Call.Reply Unit) _) = 0 := by
  unfold win chance
  simp [lawWith, PMF.pure_map, PMF.bind_const]
end Seed.OwnKeys.Search.Witness
