import Sylvanite.Spec.Sponge.Model
import Sylvanite.Proof.Math.Oracle.Sim
/-!
The proof of indifferentiability compares probabilities of transcripts. `hat` makes a program end
by computing its hash queries through the permutation. A run of the ideal world that ends in a
`Full` state is then at least as likely in the real world (Ratio.lean), and a run ends in another
state only if a fresh capacity value repeats an old one (Bad.lean).
-/
namespace Sylvanite.Sponge
variable {M R C α : Type} (S : Sponge M R C)

/-- Absorbs blocks from the state `s` by calling the permutation. -/
def walk : List R → R × C → Prog M R C (R × C)
  | [], s => .pure s
  | b :: p, s => .query (.inl (.fwd (S.xor s.1 b, s.2))) (walk p)

def walkAll : List M → Prog M R C Unit
  | [] => .pure ()
  | m :: ms => (S.walk (S.pad m) S.iv).bind fun _ => walkAll ms

/-- Runs `c`, then walks through the messages `ms` and those that `c` hashed. -/
def hat : Prog M R C α → List M → Prog M R C α
  | .pure a, ms => (S.walkAll ms).bind fun _ => .pure a
  | .query (.inl q) k, ms => .query (.inl q) fun r => hat (k r) ms
  | .query (.inr m) k, ms => .query (.inr m) fun r => hat (k r) (m :: ms)
  | .sample p k, ms => .sample p fun b => hat (k b) ms

variable [DecidableEq M]

/-- The state of the ideal world. -/
abbrev St (M R C : Type) := Tab R C × Log M fun _ => R

/-- The number of nodes whose path is a padded message. -/
def asked (t : Tab R C) : ℕ := t.nodes.countP fun n => (S.unpad n.path).isSome

def Extends (π : Equiv.Perm (R × C)) (t : Tab R C) : Prop := ∀ e ∈ t.pairs, π e.1 = e.2

/-- The pairs are part of a permutation and determine every value in the oracle's table, which has at least
`asked` entries. -/
structure Full (s : St M R C) : Prop where
  ins : (s.1.pairs.map Prod.fst).Nodup
  outs : (s.1.pairs.map Prod.snd).Nodup
  count : S.asked s.1 ≤ s.2.length
  hash : ∀ π, Extends π s.1 → ∀ m a, s.2.get m = some a → S.hash π m = a

variable [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C]

/-- A run of the ideal world with its final state. -/
noncomputable def idealRun (l : ℕ) (c : Prog M R C α) : PMF (α × St M R C) :=
  Comp.run (S.ideal l).step c (S.start, [])

def RatioGoal (l : ℕ) : Prop := ∀ (α : Type) (c : Prog M R C α) (E : α → Prop),
  Pr (S.idealRun l c) (fun o => E o.1 ∧ S.Full o.2) ≤ Pr (S.rpm.run c) E

def BadGoal (l : ℕ) : Prop := ∀ (α : Type) (c : Prog M R C α) (N : ℕ), c.Cost S.calls N →
  c.Cost (S.long l) 0 →
  Pr (S.idealRun l (S.hat c [])) (fun o => ¬ S.Full o.2) ≤ (N : ENNReal) ^ 2 / Fintype.card C

end Sylvanite.Sponge
