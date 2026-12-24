import MoulinHelped.Sealed.Keys.RealKem.OneKey.Statement
import MoulinHelped.Sealed.Keys.Stored.More
/-! # Helped Moulin, key runs with a KEM that all can run: stored shares are consistent

The scheme and the terms of the KEM are those of `RealKem/Layer` and `RealKem/Statement`, and the lists and events are those of `Keys/Stored`. The limits of both folders hold here, but for the
sentences of `Keys/Stored` on the ideal KEM. The premises are `Sized`, `Room`, at most 2^64 steps and at most S starts of key runs among M steps, where the cap of 2^59 steps of `RealKem/Statement` is not asked. The claims read the final state of the game. They cover each
share that an honest machine ever stored, in any copy and on any sharing, while each session of each key has a good party and the caps on identifiers hold. A committee of N ≤ 128 parties bears f static
corruptions with f < T and 2 f < N.

*The test.* The solvers of IND-CCA2 decide the event in their last step. Where no sharing of a key has more than f honest holders, the event of `Keys/Stored` asks whether t has a valid
preimage, which a test on the stored shares alone cannot decide without a search for a key. So the event here is a test with no search. That it has none is by
reading: the bounds and the circuits hold by the same proofs for a test that searches, since work is not counted. A test that takes the key from the honest runs
of its key generation is not built here. A sharing is full if more than f honest members hold a share. The test interpolates the value at 0, with the key and
the tags,
from each full sharing and holds each sharing under the same key number against it. It also compares seeds, public vectors and two values of one member. Shares are torn exactly if they fail the
test, or if some key number has no full sharing and no valid key (`TestIsExact`). This last case has no bound here, so the claim is weaker than with the ideal KEM. The list holds honest holders alone, so in a
committee of 2 f + 1 with f corrupt members one withheld reply leaves a sharing that is not full, and the test may read no value of the key. The network can keep a key in this case at will, by handing the last reply to at most f honest parties. A sharing is full once the
honest parties among more than 2 f members hold it (`FullWhenHeld`). So a batch has a full sharing once its honest parties hold it (`TaskFull`). A resharing has T old parties, of which one may be honest, so a key can move from a sharing that is not full. No claim joins
these facts along a run.

*The bound.* A failed test, a holder outside its committee, or two names of a pair key at two honest holders of one sharing cost 2^-329 for each run and 2^-146 for each key that the caps allow, the terms
of the layer, with 2^-183 for each step for a guessed verdict, and the terms of the KEM, each once. Each step is charged as many runs as there are machines, up to 256. The terms of the KEM are two advantages in IND-CCA2 for this
goal, failures and repeats, so this claim rests on the KEM. The event is on names of pair keys. One name gives one key if both ciphertexts decapsulate to the secrets that their makers kept
(`RealKem/Witness`, on single steps), and no claim bounds the chance that two holders form two keys from one name. The model has no report, so no claim says that each honest member has stored.
Records only grow and match the steps that stored (`Grows`). `Paired`, `KeyStays` and `Later` of `Keys/Stored` have no form here.

*The solvers.* `SolverCounted`, `Joined`, `SingleCounted` and `PerKey` hold for each goal, so for this one. `TestedInBound` names the circuits, with the limits of `RealKem/Algorithm` and `RealKem/OneKey`: the counted calls
reach private oracles alone, and no count bounds an advantage. The test calls ExpandA once for each stored share, and a step stores at most one. Its work is free code with no count. Copies store again, so 2^54 steps
can store about 2^53 shares. As written the test runs over pairs of shares and scans the list twice over for each, about 2^212 units of work there, at which a search for coins gives 2^-13 at 2^31 starts and empties the bound with a start at each step. One full sharing for each
key number is enough (`OneSuffices`), so with an index the work is near linear, about 2^72 units beside the scans for names, budget and caps, and the prices below hold for this form alone (by reading, with no claim). Values are functions on all places, so the test is finite only on values
that are cut to finitely many places, as stored values are (by reading, with no claim).

*Figures.* At 256 machines, 2^54 steps, 2^31 starts of key runs, 2^64 runs and a cap of 2^23 keys, with the rates 2^-174 and 2^-255 as premises, the bound without the two advantages is at most 2^-119 for 2^128
classical calls, and between 2^-92 and 2^-90 for 2^128 calls in superposition in 2^32 layers with 2^64 classical calls. The advantages lead: a search for coins prices each at about 2^-97 at 2^128 classical
steps and 2^-63 at 2^128 quantum steps in depth 2^32, and 2^-74 and 2^-40 with a start at each step (by hand; no premise caps the depth of work on the KEM). So by this search the whole bounds are about 2^-96 and 2^-62, and 2^-73 and 2^-39 with a start at each step, the quantum ones up to four times more at the counts of the circuits. About 2^24 steps pass the cap on keys
and end the claim. `Uncapped` drops the caps once they reach the steps, at 2^-146 for each step. With such caps and a start at each step, the two figures are at most 2^-91 and 2^-89, and the term for keys, 2^-92, lies above the classical search for coins at 2^31 starts, and below the lattice estimate there (2^-84.3 for both advantages). The classical bound is empty from 2^255 calls, and the quantum one once calls times layers reach 2^252,
from about 2^170 classical calls, or once classical calls times the square of quantum calls reach about 2^509. The search for coins leaves out the lattice
problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each classical figure of the search loses 11.7
bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits sooner (3.4 bits at the core-SVP estimate
of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In depth 2^32 the search still leads, by 2.5
bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up to 2^8 times more challenges, which costs
up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.RealKem
open MoulinMajority Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {W : Wire G}

/-! ## A test with no search for a key -/
section
variable (l : Kept G) (key : KeyInfo)
/-- The members that hold a share of this sharing. -/
def holders : Finset (Party G) := {j ∈ G.members key.committee | ∃ y ∈ l, y.1 = j ∧ y.2.1 = key}
/-- The first share of j in the list. -/
def shareOf (j : Party G) : Vals := ((l.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)).getD 0
/-- More than f members hold a share. -/
def Full : Prop := G.f key.committee < #(holders l key)
/-- The value that the shares of all holders give at 0. -/
def opened : Vals := through G.point (holders l key) (shareOf l key) 0
/-- The key in a value. -/
def keyIn (u : Vals) : Pair := both fun i => (u i).1.valMinAbs
/-- The f least holders. -/
def base : Finset (Party G) := (((holders l key).sort (· ≤ ·)).take (G.f key.committee)).toFinset
/-- The polynomial through y at 0 and their shares. -/
def line (y : Vals) (e : ℕ) : Vals := through (·.elim 0 G.point) (insertNone (base l key)) (·.elim y (shareOf l key)) e
/-- The key k is in range, passes the key test and has the image t under A. The value u holds k with true tags. -/
def Valid (G : Setup) (key : KeyInfo) (A : Mat) (k : Pair) (u : Vals) : Prop := let r := (G.params key.committee).row
  InRange k ∧ Moulin.Proof.Passes r k ∧ Common.image A k = key.t ∧ cut (2944, 1280) u = keyAndGram r k ∧ byCoef (369, 81) (fun b => shareBlock u b * tagKey u - tagAt u b) = 0
/-- Each share of a member lies on the polynomial through u. -/
def Lies (u : Vals) : Prop := ∀ x ∈ l, x.2.1 = key → x.1 ∈ G.members key.committee → x.2.2 = line l key u (G.point x.1)
/-- Two shares x and y under one key number differ in seed or public vector, or are two values of one member in one sharing, or the sharing of x is
full and that of y does not fit the value that it gives. -/
def Caught (A : Shared.Gauss.Key → Mat) : Prop := ∃ x ∈ l, ∃ y ∈ l, y.2.1.keyNo = x.2.1.keyNo ∧ ((y.2.1.rho, y.2.1.t) ≠ (x.2.1.rho, x.2.1.t) ∨
  (y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ x.1 ∈ G.members x.2.1.committee ∧ y.2.2 ≠ x.2.2) ∨
  Full l x.2.1 ∧ ¬ (Valid G y.2.1 (A x.2.1.rho) (keyIn (opened l x.2.1)) (opened l x.2.1) ∧ Lies l y.2.1 (opened l x.2.1)))
/-- What the test does not see: no sharing under some key number is full, and no key and value are valid for all of them. -/
def Unopened (A : Shared.Gauss.Key → Mat) : Prop := ∃ x ∈ l, (∀ y ∈ l, y.2.1.keyNo = x.2.1.keyNo → ¬ Full l y.2.1) ∧
  ¬ ∃ k u, ∀ y ∈ l, y.2.1.keyNo = x.2.1.keyNo → Valid G y.2.1 (A x.2.1.rho) k u
/-- The test, with the matrix of each seed from ExpandA. -/
def test : X Bool := do
  let m ← (l.map (·.2.1.rho)).mapM fun ρ => (ρ, ·) <$> call (Ora.a ρ)
  pure (decide (Caught l fun ρ => (m.lookup ρ).getD 0))
end
/-- The stored shares fail the test or two holders hold two names, within the budget, and within the caps if cap is set. -/
def split (cap : Bool) : Goal (layered W) Unit := fun _ g => do
  pure (((← (test (kept g)).via fun z => .ask (.inl (.inl z)) .ret) ∨ Unpaired g) ∧ Budget g.log ∧ (cap → Capped g.log))

/-! ## The claims -/
/-- Shares are torn exactly if they fail the test or lie in the case that it does not see. -/
def TestIsExact : Prop := ∀ (G : Setup) (l : Kept G) A, G.Ok → (l.Torn A ↔ Caught l A ∨ Unopened l A)
/-- One full sharing for each key number is enough: if all sharings fit what it gives, they fit what each other full sharing gives. -/
def OneSuffices : Prop := ∀ (G : Setup) (l : Kept G) (A : Shared.Gauss.Key → Mat), G.Ok → let fit (x y : Party G × KeyInfo × Vals) := Valid G y.2.1 (A x.2.1.rho) (keyIn (opened l x.2.1)) (opened l x.2.1) ∧ Lies l y.2.1 (opened l x.2.1)
  ∀ z ∈ l, Full l z.2.1 → (∀ y ∈ l, y.2.1.keyNo = z.2.1.keyNo → y.2.1.rho = z.2.1.rho ∧ fit z y) →
    ∀ x ∈ l, x.2.1.keyNo = z.2.1.keyNo → Full l x.2.1 → ∀ y ∈ l, y.2.1.keyNo = x.2.1.keyNo → fit x y
/-- A sharing is full once the honest parties among more than 2 f members hold it. -/
def FullWhenHeld : Prop := ∀ (G : Setup) (l : Kept G) (key : KeyInfo), G.Ok → ∀ s ⊆ G.members key.committee,
  2 * G.f key.committee < #s → (∀ j ∈ s \ G.corrupt, ∃ v, (j, key, v) ∈ l) → Full l key
/-- So each batch that passes the tests on tasks has a full sharing once its honest parties hold it. -/
def TaskFull : Prop := ∀ (G : Setup) (l : Kept G) S key K, G.Ok → (Task.batch S key K : Task G).Ok →
  (∀ j ∈ S \ G.corrupt, ∃ v, (j, key, v) ∈ l) → Full l key
/-- Against a classical adversary with n calls. -/
def Consistent : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n M S A, Sized K → Room G M → M ≤ 2 ^ 64 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Paced A M S → reach K W (split true) A ≤ G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146 + addedTerm' (.counted n) G (own G M) M + kemTerm K W (split true) M S A
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def ConsistentQuantum : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n d h M S (A : Attacker K W Unit), Sized K → Room G M → M ≤ 2 ^ 64 →
  A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S → let v := Gains.quantum n d h
  Near (reach K W (split true) A.shadow) (G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146) (rootTerm' v G (own G M) M)
    (addedTerm' v G (own G M) M + kemTerm K W (split true) M S A.shadow)
/-- The event with forks that the committees bear lies within the budget. -/
def ConsistentBorne : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) (e e' : ℕ → ℕ) A, G.Ok → Bears G e e' →
  reach K W (fun _ g => do pure (((← (test (kept g)).via fun z => .ask (.inl (.inl z)) .ret) ∨ Unpaired g) ∧ Forked g.log e e' ∧ Capped g.log)) A ≤
    reach K W (split true) A
/-- The caps leave the goal once they reach the steps and the corrupt machines together. -/
def Uncapped : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) M A, Sends Threshold.Move.isOracle A M → #G.corrupt + M ≤ G.maxKeys →
  #G.corrupt + M ≤ G.maxReshares → reach K W (split false) A ≤ reach K W (split true) A
/-- A move leaves the records of each machine in place. On each path the public parts of the records of a machine are those under which its steps stored, in order. -/
def Grows : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) (o : (z : Oracle G) → Oracle.Ans G z), let game : Model (real K W) := .static fun c => c.T - 1
  (∀ x g, ∀ y ∈ (fixed o (game.answer x g)).support, ∀ i, ((plain g).state i).2.records <+: ((plain y.2).state i).2.records) ∧
  ∀ (α : Type) (A : Threshold.Adversary (real K W) α), ∀ y ∈ (fixed o (game.play G.corrupt A)).support, ∀ i, ((plain y.2).state i).2.records.map (·.1) =
    (plain y.2).log.events.reverse.filterMap fun | .step j _ _ z _ => if j = i then z.stored else none | _ => none
/-- The calls of private oracles that a solver makes for N steps, with one more for each step in the test. -/
def testCalls (G : Setup) (N : ℕ) : ℕ := (14 * G.n + 5121) * N
/-- Each of the two advantages in the quantum bound is the advantage of the named circuit of its solver, and each solver for one key acts as a named circuit. -/
def TestedInBound : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) named m (A : Attacker K W Unit) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h → let n := testCalls G N + 1 * h
  (let L := attacking K named W (split true) m
    ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), ∀ b,
    let C := Hop.general L (fun _ => false) A b n 1 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 1 * q) (2 * 1 * d) n ((ManyKeys.toMany (kit K G m)).run ((solver K named W (split true)).run A.shadow)) C ∧
      advantage K W named (split true) m A.shadow = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)) ∧
  ∀ c j b, ∃ D, Moulin.TwoPhase.Circuit (((solver K named W (split true)).comp (toKem (kit K G m) c j)).comp StandardKem.toStandard) (fun _ => false) A 1 q d n b D ∧
    (∀ i, Quantum.Same (single K named W (split true) m c j A.shadow i) (D i)) ∧
    StandardKem.standard K (single K named W (split true) m c j A.shadow) = StandardKem.standard K D
/-- The bounds without the two advantages, among 256 machines at 2^54 steps, for a failure rate of 2^-174 and a spread of 2^-255, at 2^128 classical calls, and at 2^128 calls in
superposition in 2^32 layers with 2^64 classical calls: with 2^31 starts of key runs and caps of 2^64 runs, 2^23 keys and 2^54 resharings, and with a start at each step and caps above the steps. -/
def ConsistentFigures : Prop := let rest (G : Setup) (S : ℕ) : ℝ := G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146 + slips G (2 ^ 54) S (1 / 2 ^ 174) (1 / 2 ^ 255)
  let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  let whole (G : Setup) (S : ℕ) := (√(rest G S + addedTerm' v G (own G (2 ^ 54)) (2 ^ 54)) + rootTerm' v G (own G (2 ^ 54)) (2 ^ 54)) ^ 2
  (∃ G : Setup, G.n = 256 ∧ G.maxRuns = 2 ^ 64 ∧ G.maxKeys = 2 ^ 23 ∧ G.maxReshares = 2 ^ 54 ∧ Room G (2 ^ 54) ∧
    rest G (2 ^ 31) + addedTerm' (.counted (2 ^ 128)) G (own G (2 ^ 54)) (2 ^ 54) ≤ 1 / 2 ^ 119 ∧ 1 / 2 ^ 92 ≤ whole G (2 ^ 31) ∧ whole G (2 ^ 31) ≤ 1 / 2 ^ 90) ∧
  ∃ G : Setup, G.n = 256 ∧ G.n + 2 ^ 54 ≤ G.maxKeys ∧ G.n + 2 ^ 54 ≤ G.maxReshares ∧ Room G (2 ^ 54) ∧
    rest G (2 ^ 54) + addedTerm' (.counted (2 ^ 128)) G (own G (2 ^ 54)) (2 ^ 54) ≤ 1 / 2 ^ 91 ∧ whole G (2 ^ 54) ≤ 1 / 2 ^ 89
end MoulinHelped.Sealed.Keys.RealKem
