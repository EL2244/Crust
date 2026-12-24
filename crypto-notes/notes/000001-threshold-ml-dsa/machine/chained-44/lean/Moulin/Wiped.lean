import Lang.Machine
/-! Erasure: what is wiped from the secret part of a store. -/
namespace Threshold.Moulin
def Zero (b : Bytes) (x y : Nat) : Prop := ∀ n, x ≤ n → n < y → b.getD n 0 = 0
/-- Byte 0 of the public part is the state: 2 the run is under way, 3 and 4 it is past its commit point, 5 it has reported, 6 it has
ended. From state 2 on the key of ML-KEM and the encapsulated secrets are erased; from state 3 on also the secret of the session, the
keys of the run, the seeds, the room of the engine, whose bounds stand in two words of the public part, and all but 240,000 bytes of the
scratch that follows it; in 5 and 6 all, and a
store without a process (0) is zero. -/
def Wiped (s : Lang.Store) : Prop :=
  let st := s.1.headD 0; let word := fun o => ((s.1.drop o).take 8).foldr (fun x a => x + 256 * a) 0
  (st = 2 ∨ st = 3 ∨ st = 4 → Zero s.2 0 1184 ∧ Zero s.2 38176 46368) ∧
  (st = 3 ∨ st = 4 → Zero s.2 1192 1256 ∧ Zero s.2 17696 38176 ∧ Zero s.2 (67872 + word 4664) (67872 + word 4672) ∧
    Zero s.2 (307872 + word 4672) s.2.length) ∧
  (st = 0 ∨ st = 5 ∨ st = 6 → Zero s.2 0 s.2.length)
end Threshold.Moulin
