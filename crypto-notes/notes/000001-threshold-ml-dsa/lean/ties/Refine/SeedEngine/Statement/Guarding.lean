import Refine.SeedEngine.Statement.Guarded
import Refine.SeedEngine.Statement.HonestSealed
import Refine.SeedEngine.Statement.Pieces
import Refine.SeedEngine.Statement.Runs
/-! # Guards on the plans of the builder, and calls that read no seal

Section 12 of specs/seed-engine.md. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Guarding
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- **serves** returns on all plans and keys, sealed or not, and passes just the keys that the plan serves. -/
def Serves : Prop := ∀ P k, covering.Plan.serves P k ⦃ r => (r = true ↔ Served P k) ⦄
/-- **round** of the coordinator refuses a firm plan and changes nothing. -/
def RefusesFirm : Prop := Words64 → ∀ (c : relay.Relay) m, c.plan.firm.isSome → rounds c.plan < cap → relay.Relay.round c m = ok (.Err .Order, c)
/-- **These calls read no seal.** Sealed keys fit once their seal is left out, so Stores, StoresOn and HandsPieces give the values of
these calls on sealed keys too. The later calls of pieces.rs take no keys. -/
def Unread : Prop := ∀ k, let b := bareKeys k
  (Either k → Fit b) ∧ keys.Keys.impl.origin k = keys.Keys.impl.origin b ∧ keys.Keys.family k = keys.Keys.family b ∧
  keys.Keys.cheaters k = keys.Keys.cheaters b ∧ keys.Keys.signed k = keys.Keys.signed b ∧
  (∀ k', keys.Keys.beside k k' = keys.Keys.beside b (bareKeys k')) ∧ ∀ id, pieces.Pieces.new k id = pieces.Pieces.new b id

/-- The rule on guards: f + 1 or more preparers, and all online parties in a run. A lean plan is a batch on slots that all holders guard. -/
def Rule (P : Plan) : Prop := ∀ S ∈ P.seals, let U := S.guards.val
  P.terms.f.val < (members U).card ∧ U &&& preparers P = U ∧ (P.run → U = preparers P) ∧
    (S.lean → P.run = false ∧ 1 < P.terms.slots.val ∧ U = 2 ^ P.terms.n.val - 1)
/-- **Each plan of finish and of grow keeps this rule.** The call guard alone tests it. The rules that the claims on parties and on the
coordinator take (RunOk, FlowOk, Running, FlowRun, GuardedAs, GuardedFields) omit it, and they admit one guard at f = 1, whose seal reads no tag. -/
def Ruled : Prop := Words64 → (∀ c n, Build.Built c n → ∀ P ∈ Build.finish c, Rule P) ∧ (∀ c n, Spread.Built c n → ∀ P ∈ Spread.finish c, Rule P) ∧
  (∀ c n, Full.Built c n → ∀ P ∈ Full.finish c, Rule P) ∧ ∀ c, Full.May c .grow → ∀ P ∈ (Full.grow c).1, Rule P

/-- **The claims on honest sealed batches reach the plans of finish.** If all wires of the program lie on fields, so does the plan once its
guards are left out. A sealed run on such a plan that went through all rounds meets EndsSealed with no premise on the rules of the plan or
on blinds, so SealedBatch and SealedCode apply. No witness shows a run on such a plan. -/
def Built : Prop := ∀ b n, Build.Built b n → ∀ P ∈ Build.finish b,
  ((∀ x ∈ b.plan.nodes.val, PlainRing x.ring) → OnFields (barePlan P) ∧ (P.seals.isSome → GuardedFields P)) ∧
  ∀ aes k (T : Table) c x z x' m, T.Wired (barePlan P) → GoingSealed aes P k T x c →
    (∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem ∧ T.Covers j ((z j).withBlinds aes (k j)).mem) →
    SendingSealed aes P k (rounds P + 1) c.g z x' m → ClaimsHold P T.mem →
    (P.link.isSome → ∃ y, HoldAll P z y ∧ (∀ j ∈ allTargets P, ∀ l ∈ (z j).link, l.weights = y.weights) ∧ ∀ m ≤ 1, TiesHold P y T.mem m) →
    EndsSealed aes P k T c x z x' m

/-- All claims of this file. -/
def Claim : Prop := Serves ∧ RefusesFirm ∧ Unread ∧ Ruled ∧ Built

end Refine.SeedEngine.Batch.Guarding
