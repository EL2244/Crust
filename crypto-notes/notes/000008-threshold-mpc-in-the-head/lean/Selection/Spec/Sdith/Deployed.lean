import Selection.Spec.Composition
import Selection.Spec.Sdith.Compact
/-! # The threshold protocol for SDitH, with an ideal cipher -/
namespace Selection.Sdith
open Faest Protocol
open Faest.Prog hiding pure bind
variable {P : Params}

/-- The mean number of distinct calls of the cipher by `Gen`, of which 39,712 expand the matrix. -/
def GenCalls : Prop := ∀ P hashes, 39712 ≤ genCalls (P := P) hashes ∧ genCalls (P := P) hashes ≤ 39800

/-- The distinguisher of `thm:main` (b) meets the budget of `IdealBound`, with either table. -/
def BudgetMet : Prop := ∀ P (hashes : Prog Sig.empty (Hashes P)) (n qp : Nat), qp ≤ 2 ^ 64 →
  (P.cipher → hashes.expect selCalls ≤ 2 ^ 14) →
  let Calls {S : Scheme} (p : S.O.Q → Bool) (A : S.PreForger) := ∀ pk,
    (A pk).AtMost (Scheme.PreQ.calls (Scheme.Query.otherIn p)) n ∧ (A pk).AtMost Scheme.PreQ.isPre qp
  (∀ A, Calls Call.isCipher A → Budget hashes qp ((scheme P).distinguisher sim A) (n + P.verifyCalls + 39800)) ∧
  ∀ A, Calls Call.isCipher A → Budget hashes qp ((compact P).distinguisher compactSim A) (n + P.verifyCalls + 39800)

/-- A table, with its simulator and the calls of `enc` besides those of `sel`. -/
structure Table (P : Params) where
  l : Nat
  pre : PK → Vector K 5 → Prog (O P) (Pub P × Vector K 4 × Vector K l)
  rows : Indices P → List (Vector K l)
  enc : Pub P → Vector K 4 → BitVec 256 → List K → Prog (O P) (Option (Signature P))
  sim : (scheme P).Simulator
  encCalls : Nat

abbrev Table.scheme (T : Table P) : Scheme :=
  { Sdith.scheme P with
    l := T.l, pre := T.pre, preOwner := T.pre, rows ch := T.rows ch.2, enc pub a _ R := T.enc pub a R[0] }

def tables (P : Params) : List (Table P) :=
  [⟨_, pre, rows, encode, sim, 0⟩, ⟨_, compactPre, compactRows, compactEncode, compactSim, 2 * (P.leaves - 1)⟩]

def TablesAre : Prop := ∀ P, (tables P).map (·.scheme) = [scheme P, compact P]

/-- The terms that are numbers, for `qc` calls of the cipher. -/
def Table.terms (T : Table P) (qc checks : Nat) (q : Protocol.Budget) : Rat :=
  let qp := q.presign + q.sign
  let q' := qc + T.encCalls * q.sign + P.verifyCalls + 39800
  9 * q' / 2 ^ 128 + qp / 2 ^ P.level + qp * (q.fn + 2 * qp) / 2 ^ 384 + (7 * checks + q.round2) / 2 ^ 128

/-- The digests do not call the cipher, and the forger calls it `qc` times. -/
def Meets (T : Table P) [DecidableEq PK] (n t point corrupt keyBits mu digest) :
    let G : Protocol := ⟨T.scheme, n, t, point, corrupt, keyBits, mu, digest⟩
    G.BoxForger ⟨7, 128⟩ → (qc checks : Nat) → Protocol.Budget → Prop := fun A qc checks q =>
  let G : Protocol := ⟨T.scheme, n, t, point, corrupt, keyBits, mu, digest⟩
  G.Valid ∧ corrupt.length < t ∧ (∀ msg, (mu msg).AtMost Call.isCipher 0) ∧ (∀ pk msg, (digest pk msg).AtMost Call.isCipher 0) ∧
  BoxBounded A checks q ∧ q.presign + q.sign ≤ 2 ^ 64 ∧
  ∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo (Call.isFn (Scheme.Query.otherIn Call.isCipher))) qc

/-- Keys and presignatures from the box, callers that follow the rules, and either table. The reductions run `sel`
again on the rows of their sessions, and these calls add nothing. -/
def DeployedIdeal : Prop := ∀ P, ∀ T ∈ tables P, ∀ [DecidableEq PK] n t point corrupt keyBits mu digest,
  let G : Protocol := ⟨T.scheme, n, t, point, corrupt, keyBits, mu, digest⟩
  ∀ (A : G.BoxForger ⟨7, 128⟩) qc checks q, Meets T n t point corrupt keyBits mu digest A qc checks q →
  ∀ hashes : Prog Sig.empty (Hashes P), (P.cipher → hashes.expect selCalls ≤ 2 ^ 14) → ∀ rule f,
  let A' := G.behind rule (G.ofBox _ A)
  let pr (game : Prog G.S.All Bool) := mean hashes fun o => G.S.probROM o game
  pr (G.deployed _ rule f A) ≤
    pr (G.S.nmaGame (G.S.nmaForger T.sim (G.reduction A'))) + pr (G.crGame (G.collisionFinder A')) +
    (pr (G.withPrf f (G.experiment A')) - pr (G.withRandom (G.experiment A'))) + T.terms qc checks q

/-- The honest coordinator meets the hypotheses, among three holders of whom one is corrupt. In the worst case it reads all
counters. -/
def CoordinatorMeets : Prop := Nonempty (DecidableEq PK) ∧ ∀ P, ∀ T ∈ tables P, ∀ [DecidableEq PK] (h : PK → Bits → Vector K 2) msg,
  let point : Fin 3 → K := fun i => ⟨.ofNat _ (i.val + 1)⟩
  let G : Protocol := ⟨T.scheme, 3, 2, point, [2], 256, pure, fun pk m => pure (h pk m)⟩
  ∀ given known,
  let plan : Sanity.Plan G := ⟨⟨[], [0, 1, 2]⟩, #v[true, false, true], [2, 1], given, known⟩
  plan.Fits ∧ Meets T 3 2 point [2] 256 pure (fun pk m => pure (h pk m))
    (Sanity.onBox G _ [0, 2] [] fun pk => do pure (msg, ← Sanity.coordinator G plan msg msg none pk))
    (T.encCalls + if P.cipher then 3 * 2 ^ 33 else 0) 1 ⟨1, 0, 1, 2, 2⟩

/-- Two calls of the cipher count as two. -/
def MeetsCounts : Prop := ∀ P (T : Table P) [DecidableEq PK] n t point corrupt keyBits mu digest qc checks q,
  Meets T n t point corrupt keyBits mu digest (fun _ _ => .query (.fn (.other (.enc 0 0))) fun _ =>
    .query (.fn (.other (.dec 0 0))) fun _ => .pure ([], none)) qc checks q → 2 ≤ qc

/-- The numbers, for at most `Q` calls and requests of each kind and at most `2 ^ 64` presignatures. -/
def DeployedLevel : Prop := ∀ P, ∀ T ∈ tables P, ∀ (Q qc checks : Nat) (q : Protocol.Budget), q.presign + q.sign ≤ 2 ^ 64 →
  qc ≤ Q → checks ≤ Q → q.fn ≤ Q → q.round2 ≤ Q → Q ≤ 2 ^ 123 →
  T.terms qc checks q ≤ 17 * Q / 2 ^ 128 + (q.presign + q.sign + 1) / 2 ^ (P.level - 1) ∧ T.terms qc checks q < 1

end Selection.Sdith
