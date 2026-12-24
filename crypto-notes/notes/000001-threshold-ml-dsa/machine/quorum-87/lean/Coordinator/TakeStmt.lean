import Coordinator.Stmt
import Moulin.Fits
/-! The requests that a store takes. -/
namespace Threshold.Moulin.Out
open Lang Spec E2E
/-- A ready store has holders S and the bytes T, 192 + f, N, b, i from place 9080 on. A store answers a request with bytes exactly if it is Up,
M' is not empty and does not start with 255, the entry is begin just if the second mask names i, the items have the form of a phase and are unused, both
masks name holders only, and i with the first mask binds the request. -/
def Takes (code : Entry → Lang.Proc) : Prop := ∃ Rep, Refines code fits Rep ∧ ∀ W h O o x (s : Store) req M (own : Bool), Tied O o →
  Rep W (setup W h) o x s → IsBytes req → IsBytes M →
  let b := (s.1.getD · 0); let S := cut s.1 8752 (b 8743); let I := codesOf (req.drop 32)
  let bit := fun y j => (req.getD (y + j / 8) 0).testBit (j % 8); let L := S.filter fun j => j = b 9084 ∨ bit 0 j
  let l := marks O (code (if own then .begin else .assist)) [s.1, s.2, req, M, [], []]
  ¬ wrong l ∧ (heard l ≠ [] ↔ Up s ∧ M.headD 255 ≠ 255 ∧ req.length % 2 = 0 ∧ (own ↔ b 9084 ∈ asked req) ∧ Shape I ∧
    (∀ u ∈ I, b (17408 + u) = 1) ∧ (∀ j, j < 128 → bit 0 j ∨ bit 16 j → j ∈ S) ∧ 2 * (b 9081 - 192) < L.length ∧
    S.length + b 9083 ≤ 2 * L.length ∧ b 9080 ≤ (L.filter (bit 16)).length)
end Threshold.Moulin.Out
