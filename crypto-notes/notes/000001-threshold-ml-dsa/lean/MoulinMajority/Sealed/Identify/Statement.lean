import MoulinMajority.Sealed.Identify.Coordinator
/-! # Identification under the sealed layer: the claims

The coordinator and the cheaters are in `Identify/Coordinator`. With supplied draws and copies, while each session has an honest signer whose
steps lie on one line, findings are true: no honest party is named, each pair has a corrupt end, and the honest points of a list that
does not fit lie on one polynomial. So the bound of `Model/Selection` on failed sets holds. The error is that of `Model/Coordinator`,
the terms of `Sealed/Statement`, and two terms for collisions: two streams of one sender and hash that agree on 48 bytes, and two
tags with one hash. As a collision the first is 2^-129, 2^-65 and 2^-25 at 2^128, 2^160 and 2^180 classical calls. For q calls in
superposition in d layers and h classical calls it is at least 8 (d + h) (q + h)^2 / 2^384: 2^-61 at q = 2^128 and h = 2^64, and void from
h = 2^127 or q = d = 2^127. `Identify/Tight` bounds it by a search at a price, which is the smaller form from 2^100 to 2^110 classical calls on, by the claim. Pair
keys are uniform, so these figures are no margin on bytes, where the terms of ML-KEM come in.

The gains v bound the coordinator and the cheaters as one program, so its calls count beside theirs, and M counts the steps of both. A
classical program with q calls has the gains `Gains.counted q`. No quantum program of this form is built, and `Counted` charges the largest
answer of the cheaters in each round, which is loose for cheaters that spend their calls at once. `Identify/Alone` states the claims with
bounds on the cheaters alone, from the end of the set-up on, for classical programs and for quantum adversaries.

The claims ask for a code that the coordinator can read, and that each kept key is reported on each path of the set-up. The budget ranges
over all sessions of all kept keys. Online phases have six rounds. A party that is late once or refuses once counts for the whole life, so
where N - T = f one such honest party beside f corrupt ones voids the bound on failed sets. `Identify/Values` says when an honest party
counts as late. The claim with no budget is silent on the
parties that the selector blames by decoding. Findings stay with the coordinator, which is never copied and whose draws are fresh.
`Identify/Complete` says that a batch which fails before its commit point leaves a finding. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (types Room Mac)
variable {G : Setup} {V : Type} (D : Form G V)

/-- After the common parts past, the reader undoes the code on each message that the steps of party i can seal: it gives the message, the
seeds and the tags for the signers. E says what holds when the steps end. -/
def Legible (dec : Reader G) (t : Task G) (i : Party G) {O Q β : Type} {R : Q → Type} (E : List (Broadcast G) → β → Prop) :
    PartySteps G O Q R β → List (Broadcast G) → Prop
  | .send s k, past => (∀ o (seeds : Fin 64 → Dig) (tags : Party G → Mac), (i ∉ s.echo → tags = 0) →
      let x : Inner G := ({ s.body o with seeds := fun _ => none }, fun c => ((s.body o).seeds c).map fun _ => seeds c, tags)
      ∃ y ∈ dec t i past (List.ofFn (D.wire.code t i past x)), y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ ∀ j ∈ t.signers.erase i, y.2.2 j = tags j) ∧
      ∀ r l, Legible dec t i E (k r l) (r :: past)
  | .ask _ k, past => ∀ y, Legible dec t i E (k y) past
  | .done b, past => E past b
  | .fail, _ => True
/-- It does so from round 3 of each batch to the end of its load. -/
def Reads (dec : Reader G) : Prop := ∀ S key K i, let t : Task G := .batch S key K; t.Ok → i ∈ S →
  ∀ s k s' k', t.plan.party t i = .send s k → k {} 0 = .send s' k' → ∀ r l, Legible D dec t i (fun past κ => i ∈ t.signers →
    ∀ word, Legible D dec t i (fun _ _ => True) (openMaskedKey t.afterCommit i key word κ.revealed) past) (k' r l) [r]
/-- Each key that the set-up keeps was reported by an honest party. -/
def Reported : Prop := ∀ o, ∀ y ∈ (fixed o (D.driver.serve Sessions.core GameState.init)).support, ∀ x ∈ y.2.2.stored, y.1.2 x.2.1 →
  ∃ j, (j, x.2.1) ∈ y.2.2.reports
/-- The gains for hiding, reprogramming and collisions are at least 0 and grow with the calls of honest code, and those for hiding also grow with the mass of a point. -/
def Grows (v : Gains) : Prop :=
  (∀ n n' μ μ', n ≤ n' → 0 ≤ μ → μ ≤ μ' → v.hideX 1 n μ ≤ v.hideX 1 n' μ' ∧ v.hideE 1 n μ ≤ v.hideE 1 n' μ' ∧ 0 ≤ v.hideX 1 n μ ∧ 0 ≤ v.hideE 1 n μ) ∧
  (∀ n n' m μ, n ≤ n' → 0 ≤ μ → v.freshX 1 n m μ ≤ v.freshX 1 n' m μ ∧ v.freshE 1 n m μ ≤ v.freshE 1 n' m μ ∧ 0 ≤ v.freshX 1 n m μ ∧ 0 ≤ v.freshE 1 n m μ) ∧
  ∀ n n' μ, n ≤ n' → 0 ≤ μ → v.collide 1 n μ ≤ v.collide 1 n' μ ∧ 0 ≤ v.collide 1 n μ
variable {D}
/-- The chance that bad holds for a kept key, within the budget. -/
def odds (dec : Reader G) (B : Cheaters D) (n : ℕ) (bad : RunSummary G → Prop) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (bad y.1 ∧ y.1.1 ∈ g.log.pub.1 ∧ Budget g.log)) (B.joined dec n)
/-- The bound on the chance of bad. -/
def Rare (bad : (G : Setup) → RunSummary G → Prop) : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n n₀ M₀ S₀ M (v : Gains),
  G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → Grows v → v.Bounds Threshold.Move.isOracle (B.joined dec n) →
  Sends Threshold.Move.isOracle (B.joined dec n) M → let c := n₀ + own G M
  Near (odds dec B n (bad G)) (blameError G + v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- No honest party is blamed, no two honest parties form a pair, and each finding is sound. -/
def NoHonestBlamed : Prop := Rare fun G (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨
  (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1
/-- With k ≤ N - T parties that are corrupt or miss deadlines, at most maxFailures sets fail with a finding, and the rule still gives a set. -/
def FailedSetsBounded : Prop := Rare fun G (key, p, l, missed) =>
  let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.threshold key.committee
  K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)
/-- With no budget, each finding but a list that does not fit is sound, up to the two terms for collisions. -/
def SoundWithoutBudget : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains), G.Ok → Reads D dec →
  Grows v → v.Bounds Threshold.Move.isOracle (B.joined dec n) → Sends Threshold.Move.isOracle (B.joined dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y _ => pure (∃ x ∈ y.1.2.2.1,
    ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.1.committee G.corrupt (G.corrupt ∪ y.1.2.2.2) x.1)) (B.joined dec n) ≤
    v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512)
/-- A bound on the rounds of at most n batches with at most n online phases each. -/
def rounds (n : ℕ) : ℕ := n * (25 + 8 * n) + 1
/-- If each answer of the cheaters makes at most q calls and m other moves, the joined program makes a bounded number of each in a round. -/
def Counted : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n q m,
  (∀ x s, Law.Calls Threshold.Move.isOracle (B.act x s) q) → (∀ x s, Law.Calls (!·.isOracle) (B.act x s) m) →
  (∀ z, Law.Calls Threshold.Move.isOracle (B.joined dec n z) (rounds n * (4 * G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 11 + 5 * q))) ∧
    Sends Threshold.Move.isOracle (B.joined dec n) (rounds n * (2 * G.n + 5 * m))
/-- Classical and quantum gains grow. -/
def GainsGrow : Prop := (∀ q, Grows (.counted q)) ∧ ∀ q d h, Grows (.quantum q d h)
end MoulinMajority.Sealed.Identify
