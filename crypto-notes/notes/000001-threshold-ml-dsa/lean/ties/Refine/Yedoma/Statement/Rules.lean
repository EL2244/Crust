import Refine.Yedoma.Statement.Pool
import ExactSeeds.Statement.Protocol
/-! # A pool as the memory of a party of the model

The model names an item by the number of its batch and its number among those of its kind. A *naming* gives these for the names of the
code. The calls on a pool then act as the rules of Statement.Protocol, with these differences. A drop takes items in any state, and
closes their attempts first. A join closes the attempts of carried parts first. A pass closes at once the attempts that give no output
or lack a part, and holds no part that gives no output. An attempt with a mark closes with its run. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical Function
open _root_.ExactSeeds (BatchReq RunReq)
open _root_.ExactSeeds.Protocol (Local Hold Item partsOf newOf)
open profile (Kind)

/-- The model's names of items and of attempts. -/
structure Naming where
  item : Item → Name → ℕ × ℕ
  attempt : Name → ℕ × ℕ
  apart : (∀ k, Injective (item k)) ∧ Injective attempt
def itemOf : Kind → Item
  | .Fresh => .fresh
  | _ => .kept

namespace Naming
variable (ν : Naming) {N : ℕ}
/-- A state in the model, where n is the number of the batch or run that locks. A spent item is gone. -/
def hold (n : ℕ) : Pool.State → Hold
  | .free => .free
  | .locked => .locked n
  | .bound a => .bound (ν.attempt a)
  | .spent => .gone
def part (x : Pool.Held Part) : ℕ × ℕ := ν.item (itemOf x.item.kind) x.name
/-- L holds what P holds, with batch b and run n in work. Beside this L may hold only parts F that are bound to held attempts, whose
names the code forgets. -/
structure Reads (b n : ℕ) (P : Pool) (L : Local N) : Prop where
  parts : ∀ x ∈ P.parts, L.hold (itemOf x.item.kind) (ν.part x) = ν.hold b x.state
  gates : ∀ x ∈ P.gates, L.hold .gate (ν.item .gate x.name) = ν.hold n x.state
  others : ∀ k y, L.hold k y ≠ .gone → (∃ x ∈ P.parts, itemOf x.item.kind = k ∧ ν.part x = y) ∨
    (k = .gate ∧ ∃ x ∈ P.gates, ν.item k x.name = y) ∨ k = .fresh ∧ ∃ a ∈ P.attempts, L.hold k y = .bound (ν.attempt a.name)
  ready : ∀ y, L.ready y = true ↔ ∃ a ∈ P.attempts, a.started = false ∧ ν.attempt a.name = y
/-- The model's name of a part of an attempt of batch b. -/
def named (b : ℕ) (k : Kind) : Named → ℕ × ℕ
  | .new i => (b, i)
  | .carried x => ν.item (itemOf k) x
/-- r is the order o as batch b, which no held or carried item bears. -/
structure Asks (b : ℕ) (P : Pool) (o : Order) (r : BatchReq N) : Prop where
  counts : r.kept = o.kept.length ∧ r.fresh = o.fresh.length ∧ r.gates = o.gates
  attempts : r.attempts = o.attempts.map fun a => (ν.named b .Kept a.1, ν.named b .Fresh a.2)
  old : (∀ c ∈ o.carried, (ν.item (itemOf c.2) c.1).1 ≠ b) ∧ (∀ x ∈ P.parts, (ν.part x).1 ≠ b) ∧
    (∀ x ∈ P.gates, (ν.item .gate x.name).1 ≠ b) ∧ ∀ a ∈ P.attempts, (ν.attempt a.name).1 ≠ b
/-- The items of the batch with the last digest g have the number b. -/
def Numbers (b : ℕ) (o : Order) (g : Tag) : Prop :=
  (∀ i < o.kept.length, ν.item .kept ⟨g, i⟩ = (b, i)) ∧ (∀ i < o.fresh.length, ν.item .fresh ⟨g, o.index .Fresh i⟩ = (b, i)) ∧
    (∀ i < o.gates, ν.item .gate ⟨g, o.gate i⟩ = (b, i)) ∧ ∀ i < o.attempts.length, ν.attempt ⟨g, o.index .Low i⟩ = (b, i)
/-- The model's names of the attempts that p marks. -/
def those (P : Pool) (p : Pool.Attempt → Prop) : List (ℕ × ℕ) := (P.attempts.filter p).map (ν.attempt ·.name)
end Naming

/-- The items that p marks are gone, as after the ask drop on each. -/
def forget {N : ℕ} (L : Local N) (p : Item → ℕ × ℕ → Prop) : Local N := { L with hold := fun k y => if p k y then .gone else L.hold k y }
/-- A named part gives an output or is held. -/
def Pool.There (P : Pool) (made : List (Option Part)) : Named → Prop
  | .new i => ∃ x, made[i]? = some (some x)
  | .carried y => ∃ x ∈ P.parts, x.name = y
/-- Attempt i of a batch becomes ready. -/
def Pool.Binds (P : Pool) (o : Order) (made : Outputs) (i : ℕ) : Prop :=
  (∃ x, made.attempts[i]? = some (some x)) ∧ ∃ a ∈ o.attempts[i]?, P.There made.kept a.1 ∧ P.There made.fresh a.2

/-- **The rules on items are those of the model**, under a profile that carries kept parts. -/
def RulesOfModel : Prop := ∀ (p : Profile) (Γ : ExactSeeds.Profile) (ν : Naming) (b n : ℕ) (P : Pool) (L : Local Γ.N),
  Γ.carry = true → P.Sound p → ν.Reads b n P L →
  -- A run closes.
  (∀ x : ExactSeeds.Protocol.Run Γ.N, (∀ a ∈ P.attempts, a.started ↔ ν.attempt a.name ∈ x.req.attempts) →
    ∀ n', ν.Reads b n' P.closeRun (L.closeRun Γ n x)) ∧
  -- Ten bytes drop items, and close the attempts that fit or whose bound K fits.
  (∀ short, ν.Reads b n (P.dropNamed short) (forget
    (L.close Γ (ν.those P fun a => a.name.Fits short ∨ ∃ x ∈ P.parts, x.name.Fits short ∧ x.state = .bound a.name))
    fun k y => (∃ x ∈ P.parts, x.name.Fits short ∧ itemOf x.item.kind = k ∧ ν.part x = y) ∨
      k = .gate ∧ ∃ x ∈ P.gates, x.name.Fits short ∧ ν.item k x.name = y)) ∧
  -- A join finds each carried part free once its attempt is closed, from a batch with the same sets, and locks it.
  (∀ o U places (r : BatchReq Γ.N), P.admits o U = .ok places → ν.Asks b P o r →
    let L' := L.close Γ (ν.those P fun a => ∃ c ∈ o.carried, c.1 = a.kept)
    (∀ k, ∀ y ∈ partsOf r k, y.1 ≠ b → L'.hold k y = .free ∧ ∃ x ∈ P.parts, itemOf x.item.kind = k ∧ ν.part x = y ∧
      x.item.origin.preparers = U ∧ x.item.origin.online = o.online) ∧
    ν.Reads b n (P.lock places) { L' with hold := fun k y => if y ∈ partsOf r k ∧ y.1 ≠ b then .locked b else L'.hold k y }) ∧
  -- A batch fails or passes.
  (∀ o (r : BatchReq Γ.N) b', ν.Asks b P o r → ν.Reads b' n P.fail (L.verdict b r false) ∧
    ∀ made, P.MayPass p o made → ν.Numbers b o made.digest → ν.Reads b' n (P.pass o made) (forget
      ((L.verdict b r true).close Γ (((List.range o.attempts.length).filter (¬ P.Binds o made ·)).map (b, ·)))
      fun k y => y.1 = b ∧ (k = .kept ∧ made.kept[y.2]? = some none ∨ k = .fresh ∧ made.fresh[y.2]? = some none))) ∧
  -- A run starts on ready attempts and free gates, and spends a part or a gate.
  (∀ places locks (r : RunReq Γ.N), (∀ y, y ∈ r.attempts ↔ ∃ i ∈ places, ∃ a ∈ P.attempts[i]?, ν.attempt a.name = y) →
    (∀ y, y ∈ r.gates ↔ ∃ i ∈ locks, ∃ x ∈ P.gates[i]?, ν.item .gate x.name = y) →
    ν.Reads b n (P.claim places locks) { L with
      ready := fun a => if a ∈ r.attempts then false else L.ready a
      hold := fun k x => if k = .gate ∧ x ∈ r.gates then .locked n else L.hold k x }) ∧
  (∀ i, ∀ x ∈ P.parts[i]?, ν.Reads b n (P.spendPart i) (forget L fun k y => k = itemOf x.item.kind ∧ y = ν.part x)) ∧
  ∀ i, ∀ x ∈ P.gates[i]?, ν.Reads b n (P.spendGate i) (forget L fun k y => k = .gate ∧ y = ν.item .gate x.name)

end Refine.Yedoma
