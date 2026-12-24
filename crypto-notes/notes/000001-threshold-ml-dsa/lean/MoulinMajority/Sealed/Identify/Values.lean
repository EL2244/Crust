import MoulinMajority.Sealed.Identify.Statement
/-! # Identification under the sealed layer: a timely party is not counted late

An honest party counts as late here if the coordinator misses it at a start or a request, or if a finding names it as silent in any round.
Let the cheaters name the honest party j on no branch of their program and give it no order in run 0, the run number that the coordinator uses. Then j is late only if
its first refusal of a start or a request in run 0 had cause: a start on a process number that an earlier start or copy named or under a key of which j holds no share, or a request
that j had not approved. So where j has no such refusal, no message of a cheater silences j, and none in the batch or the load makes it refuse a later request. One
error covers all such parties: the two terms for collisions of `Identify/Statement`, with no budget. The second claim needs the budget, a kept key and the same premise
for all honest parties outside a set X that is fixed in advance. If no order gives them a cause, the bound on failed sets holds for X and the corrupt parties alone, at the
error of `FailedSetsBounded`. `Identify/Named` states both claims for the parties that the run left unnamed.

At 128 machines and 2^56 steps the two terms lie between 2^-129 and 2^-128 for 2^128 classical calls, the coordinator's among them, between 2^-65 and 2^-64 for 2^160,
between 2^-25 and 2^-24 for 2^180, and they are void at 2^193. No form with a search, as in `Identify/Tight`, is stated.

Limits, beside those of `Identify/Statement`. A failed online phase leaves its batch live in `Sealed/Layer`, where the specification drops it, so
it holds by construction that a message inside a phase causes no refusal of a later request. An approval names the signers and the attempts, so a retry on other attempts needs a new one.
Expiry, withdrawal and retirement are absent. The cheaters pick the key, the process numbers and the requests, and they give the approvals, so
they can always give j a cause, and then the first claim says nothing of j, before or after that refusal. By reading, the first claim needs the premise on run 0, and
`Identify/Named` has the weaker claim that holds without it. That honest members hold a share of a reported key is key consistency and is not joined here. The claims do not say that a
batch passes. `Spareable` shows that the premise can be met, and `Witness/KnockStatement` is a control. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (Shares share Room)
variable {G : Setup} {V : Type} {D : Form G V}

/-- On no branch does an answer of the cheaters name party j, or do they give it an order in run 0. -/
def Cheaters.Spare (B : Cheaters D) (j : Party G) : Prop :=
  ∀ x s, Leaves (fun y => j ∉ y.1.mute) (B.act x s) ∧ Law.Calls (fun z => decide (∃ y, z = .step j 0 (.inr y))) (B.act x s) 0
/-- A start or a request. -/
def Opening : Order G V → Prop | .start .. | .give _ (.sign ..) => True | _ => False
/-- Party j with the shares l has cause to refuse the order x after the events u. -/
def Cause (j : Party G) (l : Shares G) (u : List (Event (layered D))) : Order G V → Prop
  | .start p t _ => share l t j = none ∨ ∃ run y n, (∃ t s, .step j run (.inr (.start p t s)) y n ∈ u) ∨ ∃ q, .step j run (.inr (.copy q p)) y n ∈ u
  | .give _ (.sign _ r) => ∀ run y n, .step j run (.inl (.sign r)) y n ∉ u
  | _ => False
/-- Its first refusal of a start or a request in run 0 had cause. -/
def Excused (j : Party G) (l : Shares G) (w : Log (layered D)) : Prop := ∃ x u, (.step j 0 (.inr x) (.nothing, none) [] :: u) <:+ w.events ∧ Cause j l u x ∧
  ∀ x', Opening x' → .step j 0 (.inr x') (.nothing, none) [] ∉ u
/-- The coordinator missed party j, or a finding names it as silent. -/
def Late (y : RunSummary G) (j : Party G) : Prop := j ∈ y.2.2.2 ∨ ∃ x ∈ y.2.2.1, j ∈ x.2.silent
/-- Each honest party that the cheaters spare is late only if its first refusal had cause. -/
def LateWithCause : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains), G.Ok → Reads D dec →
  Grows v → v.Bounds Threshold.Move.isOracle (B.joined dec n) → Sends Threshold.Move.isOracle (B.joined dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (∃ j ∉ G.corrupt, B.Spare j ∧ Late y.1 j ∧ ¬ Excused j (g.state j).1.1 g.log)) (B.joined dec n) ≤
    v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512)
/-- No order to an honest party outside X in run 0 gave cause, at most N - T of the N members are corrupt or in X, and more sets fail than the rule allows
for these, or it gives no set. The key is kept and the budget holds. -/
def Overrun (X : Finset (Party G)) (y : RunSummary G) (g : Config (layered D)) : Prop :=
  let ρ := y.1.committee; let K := (G.corrupt ∪ X) ∩ G.members ρ; let e := #(G.members ρ) - G.threshold ρ
  (∀ j ∉ G.corrupt ∪ X, ∀ x a n u, (.step j 0 (.inr x) a n :: u) <:+ g.log.events → ¬ Cause j (g.state j).1.1 u x) ∧ K.card ≤ e ∧
    (maxFailures (G.f ρ) e K.card < y.2.2.1.countP (·.2.Nonempty) ∨ ∃ z, (y.2.1.pick ρ z).2 = none) ∧ y.1 ∈ g.log.pub.1 ∧ Budget g.log
/-- The bound on failed sets, for cheaters that spare all honest parties outside X. -/
def TimelySetsBounded : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) (X : Finset (Party G)) n n₀ M₀ S₀ M (v : Gains),
  G.Ok → Room D.driver n₀ M₀ S₀ M → Reads D dec → Reported D → (∀ j ∉ G.corrupt ∪ X, B.Spare j) → Grows v →
  v.Bounds Threshold.Move.isOracle (B.joined dec n) → Sends Threshold.Move.isOracle (B.joined dec n) M → let c := n₀ + own G M
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (Overrun X y.1 g)) (B.joined dec n))
    (blameError G + v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- The figures of the header. -/
def LateFigures : Prop := ∀ G : Setup, G.n = 128 →
  let e (q : ℕ) := (Gains.counted q).collide 1 (own G (2 ^ 56)) (1 / 2 ^ 384) + (Gains.counted q).collide 1 (own G (2 ^ 56)) (1 / 2 ^ 512)
  (1 / 2 ^ 129 ≤ e (2 ^ 128) ∧ e (2 ^ 128) ≤ 1 / 2 ^ 128) ∧ (1 / 2 ^ 65 ≤ e (2 ^ 160) ∧ e (2 ^ 160) ≤ 1 / 2 ^ 64) ∧
    (1 / 2 ^ 25 ≤ e (2 ^ 180) ∧ e (2 ^ 180) ≤ 1 / 2 ^ 24) ∧ 1 ≤ e (2 ^ 193)
end MoulinMajority.Sealed.Identify
