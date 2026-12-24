import LowerBounds.Aggregate.Statement
/-! # Salted, simulatable merges pay a salt for each node

A tree of proofs merges aggregates. All provers and the final verifier use one random oracle `G` of the proof system. We
count `n` nodes, each above a signer that occurs only below it. Suppose that such a node can be simulated with
no child and no signature of this signer by programming its own challenge points, and that these points hold fresh coins of the node
(a *salt*). Then the final verifier must call a point of nearly every counted node, and only the root object tells it
where they lie. So the bound prices hiding.

It says nothing of merges that hide nothing, that draw no salt, or that evaluate the hash inside the next proof.
Signatures lie among the coins `Ω` and do not depend on `G`, so `G` is not the hash of ML-DSA; `Size65` bounds that case. The verifier holds no state made with `G`. The file has no messages and counts the calls of the verifier
alone. To apply it, a reader argues that `sim` and `above` are efficient and that an accepted forged root is a forgery. -/
noncomputable section
namespace LowerBounds.Aggregate.Salt
open Classical Function Finset LowerBounds.Oracle

/-- A merge tree with `n` counted nodes, numbered so that each node comes after the nodes below it. The oracle maps `X` to
`Y`, and root objects lie in `A`. For strings of at most `B` bits, `|A| < 2^(B + 1)`. -/
structure Merge (X Y A : Type) (n : ℕ) where
  /-- Keys, signatures, the verifier's coins and the coins of the nodes that are not counted. -/
  Ω : Type
  /-- What a forger holds. -/
  V : Type
  /-- The coins of one counted node. -/
  R : Type
  /-- The simulator's coins. -/
  T : Type
  /-- The object that a node hands to its parent. -/
  Obj : Type
  [finΩ : Fintype Ω] [neΩ : Nonempty Ω] [finR : Fintype R] [neR : Nonempty R] [finT : Fintype T] [neT : Nonempty T]
  /-- All public data, the coins of the uncounted nodes outside the subtree of `u`, and all signatures but that of the
  signer who is private to `u`. -/
  shown : Fin n → Ω → V
  /-- The honest object of a node. -/
  obj : Fin n → Ω → (X → Y) → (Fin n → R) → Obj
  /-- The honest root object. -/
  root : Ω → (X → Y) → (Fin n → R) → A
  /-- The work of all nodes outside the subtree of `u`, from the object of `u` up to the root. -/
  above : Fin n → V → (X → Y) → (Fin n → R) → Obj → A
  /-- The node's own Fiat-Shamir inputs, without those of the nodes below it. -/
  points : Obj → (X → Y) → Finset X
  /-- The simulator returns an object and the answers that it programs. -/
  sim : Fin n → V → (X → Y) → T → Obj × List (X × Y)
  /-- The final verifier. -/
  ver : Ω → A → Alg X Y Bool
  root_eq : ∀ u ω G r, root ω G r = above u (shown u ω) G r (obj u ω G r)
  /-- An object does not depend on the coins of later nodes. -/
  order : ∀ u v, u < v → ∀ ω G r ρ, obj u ω G (update r v ρ) = obj u ω G r

attribute [instance] Merge.finΩ Merge.neΩ Merge.finR Merge.neR Merge.finT Merge.neT

/-- The oracle `G` with the listed answers written over it. -/
def programmed {X Y : Type} (G : X → Y) (l : List (X × Y)) (x : X) : Y := ((l.find? fun p => p.1 = x).map Prod.snd).getD (G x)

namespace Merge
variable {X Y A : Type} {n : ℕ} (M : Merge X Y A n)

/-- The coins of an experiment. The honest run ignores the last one. -/
abbrev Coins := M.Ω × (X → Y) × (Fin n → M.R) × M.T
/-- The verifier accepts `a` on the oracle `G` and calls no point of the object `o`. -/
def Misses (ω : M.Ω) (G : X → Y) (a : A) (o : M.Obj) : Prop :=
  (M.ver ω a).run G = true ∧ ∀ x ∈ asked G (M.ver ω a), x ∉ M.points o G
/-- What the simulator returns for node `u`. -/
def simulated (u : Fin n) (z : M.Coins) : M.Obj × List (X × Y) := M.sim u (M.shown u z.1) z.2.1 z.2.2.2
/-- **The forger** for node `u` simulates this node, and runs the nodes outside its subtree on the programmed oracle. Its
root object claims the private signer of `u`, whose signature it never saw. -/
def forged (u : Fin n) (z : M.Coins) : A :=
  M.above u (M.shown u z.1) (programmed z.2.1 (M.simulated u z).2) z.2.2.1 (M.simulated u z).1

/-- **Salt.** Under the oracle `G`, and whatever the other nodes draw, a node's own coins make a given point one of its points
with probability at most `s`. -/
def Salted (s : ℝ) (ω : M.Ω) (G : X → Y) : Prop :=
  ∀ u r x, (Pr fun ρ => x ∈ M.points (M.obj u ω G (update r u ρ)) G) ≤ s

variable [Fintype X] [Fintype Y]
/-- The premises, for at most `q` calls of the verifier. -/
structure Premises (q : ℕ) (δ ε ζ s β : ℝ) : Prop where
  calls : ∀ ω a G, (asked G (M.ver ω a)).length ≤ q
  /-- The honest root object is accepted. -/
  complete : 1 - δ ≤ Pr fun z : M.Coins => (M.ver z.1 (M.root z.1 z.2.1 z.2.2.1)).run z.2.1 = true
  /-- The forger's object is rejected on the true oracle. -/
  unforged : ∀ u, (Pr fun z : M.Coins => (M.ver z.1 (M.forged u z)).run z.2.1 = true) ≤ ε
  /-- The simulator programs only points of its own object. -/
  own : ∀ u z, ∀ p ∈ (M.simulated u z).2, p.1 ∈ M.points (M.simulated u z).1 (programmed z.2.1 (M.simulated u z).2)
  /-- **Simulation**, for the one test that the proof runs: whether the verifier accepts and misses the node's points. -/
  simulates : ∀ u, (Pr fun z : M.Coins => M.Misses z.1 z.2.1 (M.root z.1 z.2.1 z.2.2.1) (M.obj u z.1 z.2.1 z.2.2.1)) ≤
    (Pr fun z : M.Coins => M.Misses z.1 (programmed z.2.1 (M.simulated u z).2) (M.forged u z) (M.simulated u z).1) + ζ
  /-- The salt may fail for a share `β` of coins and oracles. If it enters through a digest of its own length, `β` is small only at a larger `s` (`Hashed.lean`). -/
  salted : (Pr fun z : M.Coins => ¬ M.Salted s z.1 z.2.1) ≤ β
end Merge

/-- **Each counted node is called.** The verifier accepts and misses the points of a node with probability
at most `ε + ζ`. -/
def Hit : Prop :=
  ∀ {X Y A : Type} [Fintype X] [Fintype Y] {n : ℕ} (M : Merge X Y A n) (q : ℕ) (δ ε ζ s β : ℝ), M.Premises q δ ε ζ s β →
    ∀ u, (Pr fun z : M.Coins => M.Misses z.1 z.2.1 (M.root z.1 z.2.1 z.2.2.1) (M.obj u z.1 z.2.1 z.2.2.1)) ≤ ε + ζ

/-- **Size of the root object.** Allow `k` missed nodes. The other `n - k` nodes cost `log₂(1/(q s))` bits each, less the
bits that name the missed nodes. -/
def Size : Prop :=
  ∀ {X Y A : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype A] {n : ℕ} (M : Merge X Y A n) (q k : ℕ) (δ ε ζ s β : ℝ),
    M.Premises q δ ε ζ s β → 0 ≤ s → k ≤ n →
    1 - δ - β - n * (ε + ζ) / (k + 1) ≤ Fintype.card A * (n.choose k * (q * s) ^ (n - k))

/-- **In bits.** Salts of `lam` bits and `2^c` calls cost `lam - c` bits a node while `δ + β + n (ε + ζ)` is small. Salts of 256 bits and
`2^30` calls cost 224.1 bits a node while `δ + β + 128 (ε + ζ)` is small. -/
def Bits : Prop :=
  ∀ {X Y A : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype A] {n : ℕ} (M : Merge X Y A n) (δ ε ζ β : ℝ),
    (∀ lam c : ℕ, M.Premises (2 ^ c) δ ε ζ (1 / 2 ^ lam) β → 0 < 1 - δ - β - n * (ε + ζ) →
      (lam - c) * n - Real.logb 2 (1 / (1 - δ - β - n * (ε + ζ))) ≤ Real.logb 2 (Fintype.card A)) ∧
    (M.Premises (2 ^ 30) δ ε ζ (1 / 2 ^ 256) β → 0 ≤ ε + ζ → 0 < 1 - δ - β - 128 * (ε + ζ) →
      224.1 * n - Real.logb 2 (1 / (1 - δ - β - 128 * (ε + ζ))) ≤ Real.logb 2 (Fintype.card A))
end LowerBounds.Aggregate.Salt
