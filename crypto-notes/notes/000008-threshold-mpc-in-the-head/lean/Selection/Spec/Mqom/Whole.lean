import Selection.Spec.Single
import Selection.Spec.Mqom.Seeded
/-! # The game with public presignatures for the fast set with correlated trees -/
namespace Selection.Mqom
open Faest Scheme

/-- The forger makes `q` calls of `Hash₁`, `Hash₂` and `Hash₄`, which are random oracles, and `qc` calls of the ideal
cipher under keys whose last bit is 0. The number `q'` adds the calls of `Gen` and of one verification. If `seeded`, the
second oracle for presignatures runs the specified signer. -/
def PreBoundFast : Prop := ∀ seeded (H : Hashes .fast) (A : (withOwner .fast seeded).PreForger) (q qc qp : Nat),
  let S := withOwner .fast seeded
  let q' := qc + 2 * 4288 + 26078
  let B := reduction 4 qp (S.distinguisher sim A)
  S.Bounded A q qp → (∀ pk, (A pk).AtMost (PreQ.calls (Query.otherIn Call.counts)) qc) → qp ≤ 2 ^ 64 →
  icm (fun E => S.probROM ((cipherIn H).fns E) (S.preGame A)) ≤
    icm (fun E => S.probROM ((cipherIn H).fns E) (S.nmaGame (S.nmaForger sim A))) + advPgow H B +
      (if seeded then 8 else 4) * q' / 2 ^ 128 + qp / 2 ^ 111 + (q + qp) / 2 ^ 190 ∧
  ∀ pk, (B pk).AtMost GuessQ.isGuess (8 * (q' + 26078 * qp))

end Selection.Mqom
