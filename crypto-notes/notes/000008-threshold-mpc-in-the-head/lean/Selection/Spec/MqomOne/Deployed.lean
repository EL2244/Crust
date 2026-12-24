import Selection.Spec.Composition
import Selection.Spec.MqomOne.Compact
/-! # The threshold protocol for the fast set with one tree and the compact table, with an ideal cipher -/
namespace Selection.MqomOne
open Faest Protocol Mqom

/-- As `Mqom.DeployedIdeal`, without the term for PGOW. For each signature of the owner, `enc` makes at most 61,033 calls. -/
def DeployedIdeal : Prop := ∀ [DecidableEq (PK .fast)] n t point corrupt mu digest,
  let G : Protocol := ⟨compact .fast, n, t, point, corrupt, 256, mu, digest⟩
  G.Valid → corrupt.length < t → (∀ msg, (mu msg).AtMost Mqom.Call.counts 0) →
  (∀ pk msg, (digest pk msg).AtMost Mqom.Call.counts 0) →
  ∀ rule (H : Hashes .fast) f (A : G.BoxForger ⟨5, 128⟩) (checks qc : Nat) q, BoxBounded A checks q →
  (∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo (Call.isFn (Scheme.Query.otherIn Mqom.Call.counts))) qc) →
  let qp := q.presign + q.sign
  let q' := qc + 61033 * q.sign + 2 * 4288 + 26111
  let A' := G.behind rule (G.ofBox _ A)
  let pr (game : Prog G.S.All Bool) := icm fun E => G.S.probROM ((cipherIn H).fns E) game
  qp ≤ 2 ^ 64 →
  pr (G.deployed _ rule f A) ≤
    pr (G.S.nmaGame (G.S.nmaForger compactSim (G.reduction A'))) + pr (G.crGame (G.collisionFinder A')) +
    (pr (G.withPrf f (G.experiment A')) - pr (G.withRandom (G.experiment A'))) +
    8 * q' / 2 ^ 128 + qp / 2 ^ 110 + ((q.fn + 4 * qp : Nat) : Rat) / 2 ^ 190 +
    ((5 * checks + q.round2 : Nat) : Rat) / 2 ^ 128

end Selection.MqomOne
