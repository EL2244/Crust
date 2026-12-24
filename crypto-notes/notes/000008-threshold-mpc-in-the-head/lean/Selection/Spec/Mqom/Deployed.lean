import Selection.Spec.Composition
import Selection.Spec.Mqom.Seeded
/-! # The threshold protocol for the fast set with correlated trees, with an ideal cipher -/
namespace Selection.Mqom
open Faest Protocol

/-- The forger makes `qc` calls of the cipher under keys whose last bit is 0, and the digests make none. The number `q'`
adds the calls of `enc` for the owner's signatures, of `Gen` and of one verification. If `seeded`, the owner
runs the specified signer. -/
def DeployedIdeal : Prop := ∀ seeded [DecidableEq (PK .fast)] n t point corrupt mu digest,
  let G : Protocol := ⟨withOwner .fast seeded, n, t, point, corrupt, 256, mu, digest⟩
  G.Valid → corrupt.length < t → (∀ msg, (mu msg).AtMost Call.counts 0) →
  (∀ pk msg, (digest pk msg).AtMost Call.counts 0) →
  ∀ rule (H : Hashes .fast) f (A : G.BoxForger ⟨5, 128⟩) (checks qc : Nat) q, BoxBounded A checks q →
  (∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo (Call.isFn (Scheme.Query.otherIn Call.counts))) qc) →
  let qp := q.presign + q.sign
  let q' := qc + 4352 * q.sign + 2 * 4288 + 26078
  let A' := G.behind rule (G.ofBox _ A)
  let B := Mqom.reduction 4 qp (G.S.distinguisher sim (G.reduction A'))
  let pr (game : Prog G.S.All Bool) := icm fun E => G.S.probROM ((cipherIn H).fns E) game
  qp ≤ 2 ^ 64 →
  pr (G.deployed _ rule f A) ≤
    pr (G.S.nmaGame (G.S.nmaForger sim (G.reduction A'))) + advPgow H B + pr (G.crGame (G.collisionFinder A')) +
    (pr (G.withPrf f (G.experiment A')) - pr (G.withRandom (G.experiment A'))) +
    (if seeded then 8 else 4) * q' / 2 ^ 128 + qp / 2 ^ 111 + ((q.fn + 4 * qp : Nat) : Rat) / 2 ^ 190 +
    ((5 * checks + q.round2 : Nat) : Rat) / 2 ^ 128 ∧
  ∀ pk, (B pk).AtMost GuessQ.isGuess (8 * (q' + 26078 * qp))

/-- The hypotheses hold for three holders, `t = 2`, digests from `Hash₃` and the honest coordinator. -/
def CoordinatorMeets : Prop := ∀ seeded [DecidableEq (PK .fast)] msg first,
  let mu (m : Bits) : Prog (O .fast) Bits := do pure (toBits (← hash .hash3 m))
  let digest (pk : PK .fast) (m : Bits) : Prog (O .fast) (Vector K 2) := do
    let y ← hash .hash3 (pk.bits ++ m)
    pure #v[⟨y.extractLsb' 0 128⟩, ⟨y.extractLsb' 128 128⟩]
  let G : Protocol := ⟨withOwner .fast seeded, 3, 2, fun i => ⟨.ofNat _ (i.val + 1)⟩, [2], 256, mu, digest⟩
  ∀ given known,
  let p : Sanity.Plan G := ⟨⟨[], [0, 1, 2]⟩, #v[true, false, true], [2, 1], given, known⟩
  let A := Sanity.onBox G ⟨5, 128⟩ first [] fun pk => do pure (msg, ← Sanity.coordinator G p msg msg none pk)
  G.Valid ∧ p.Fits ∧ (∀ m, (mu m).AtMost Call.counts 0) ∧ (∀ pk m, (digest pk m).AtMost Call.counts 0) ∧
  BoxBounded A 1 ⟨3, 0, 1, 2, 2⟩ ∧
  ∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo (Call.isFn (Scheme.Query.otherIn Call.counts))) 4352

end Selection.Mqom
