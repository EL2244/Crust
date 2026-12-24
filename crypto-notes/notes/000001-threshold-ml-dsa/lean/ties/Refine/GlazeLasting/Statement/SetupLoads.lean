import Refine.GlazeLasting.Statement.SetupRounds
/-! # The store of a set-up is one that loads -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Trees (names)

/-- The run is that of the member μ, and its trees bear the names of its sid and of their ends. Before sid is fixed, in round 0, it holds no tree. -/
structure Named {ε ω : Type} (μ : Member) (r : Run' ε ω) : Prop where
  member : r.ask.key = μ.key ∧ r.π.place = μ.party ∧ r.ask.T = μ.T ∧ r.ask.N = μ.pairs.length ∧ r.own = μ.pairs[μ.party]!
  early : r.ch.task ≠ none → r.round = 0 ∧ r.proving = [] ∧ r.holding = [] ∧ r.provers = [] ∧ r.verifiers = []
  proving : ∀ k, ∀ x ∈ r.proving[k]?, ∀ p ∈ x, p.names = names r.ch.sid μ.party (partner μ.party k) 0
  holding : ∀ k, ∀ x ∈ r.holding[k]?, ∀ v ∈ x, v.names = names r.ch.sid (partner μ.party k) μ.party 0
  provers : ∀ k, ∀ p ∈ r.provers[k]?, p.names = names r.ch.sid μ.party (partner μ.party k) 0
  verifiers : ∀ k, ∀ v ∈ r.verifiers[k]?, v.names = names r.ch.sid (partner μ.party k) μ.party 0

/-- **Set-up and load join.** A start gives a named run and each reply keeps it so. A store that ends a named run, and that the code holds, has the form of a store of the
member, so Store.Returns loads its bytes. -/
def Loads : Prop := ∀ [moulin_core.Ext] (ε ω : Type) O (E : MoulinUnaided.Wire.Engine ε ω) plan G X (μ : Member) ready,
  (∀ a task count fresh y, μ.Sized → Run'.start O E ready μ a task count fresh = .ok y → Named μ y.2) ∧
  ∀ (r : Run' ε ω) y z, Named μ r → (r.take O E plan G X ready y).run = some (.ok z) →
    (∀ s ∈ z.2, Named μ s) ∧ ∀ σ s, z.1 = .done σ → IsStore s σ → σ.Of μ

end Refine.GlazeLasting.Setup
