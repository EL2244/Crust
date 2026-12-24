import Sponge.FiveDef
import Sponge.Keccak
/-! The sponge for five functions, block by block. -/
namespace Threshold.Sponge.Five

theorem sponge_short (π : St → St) {d : Dom} {M : Bytes} (h : ¬(d = .shake128 ∧ 168 ≤ M.length)) (j : Nat) :
    sponge π (d, M, j) = Sponge.sponge π (d, M, j) := if_neg h
theorem sponge_eq (π : St → St) (d : Dom) (M : Bytes) (j : Nat) (i : Fin 64) : sponge π (d, M, j) i =
    Nat.repeat π ((64 * j + i) / rate d M) (absorb π (rate d M) ((padded d M).length / rate d M) (fun _ => 0) (padded d M))
      (.ofNat 200 ((64 * j + i) % rate d M)) := by
  by_cases h : d = .shake128 ∧ 168 ≤ M.length
  · rw [show padded d M = _ from if_pos h, ← over_eq π (by rw [rate, if_pos h]; split <;> decide) (by decide)]
    exact congrFun (if_pos h) i
  · rw [sponge_short π h, Sponge.sponge_eq, show padded d M = _ from if_neg h, show rate d M = _ from if_neg h]
/-- The same as one function, for evaluation. -/
def byBlocks (π : St → St) : XQ → E2E.Y := fun (d, M, j) i =>
  Nat.repeat π ((64 * j + i) / rate d M) (absorb π (rate d M) ((padded d M).length / rate d M) (fun _ => 0) (padded d M))
    (.ofNat 200 ((64 * j + i) % rate d M))
theorem sponge_blocks (π : St → St) : sponge π = byBlocks π := funext fun (d, M, j) => funext (sponge_eq π d M j)
end Threshold.Sponge.Five
