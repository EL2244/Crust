import Aggregate.Descent.Statement
/-! # The relations of the tree, on tuples

Wraps, joins and the outer relation, as far as they act on levels, public values and tuples. All other tests (the
verifiers, the Merkle path and the fold) are a parameter. Here an object is bad if its tuple is not decodable, and the
three laws of the descent are theorems: the law `down` follows from the copy that a wrap makes and from `Join`. That the
built circuits enforce these relations is stated in `Aggregate.Trees`, under tests on their term lists. -/
noncomputable section
namespace Aggregate.Descent
open Classical Finset
variable (ι κ : Type) (P : ℕ)

/-- A tuple as a statement writes it, with a digest in place of the phase. -/
structure Written (Dig : Type) where (set : Finset ι) (cs ci : ℕ) (digest : Dig)
/-- `Pub` holds the key of the middle proof system, the commitment, the salt and the message. `Inner` is an inner
statement with its proof, and `tuple` reads its signers in a given block of the list. Digests add. -/
structure Parts where
  (Pub Block Inner Proof Claim Dig : Type) [adds : AddZeroClass Dig]
  tuple : Block → Inner → Written ι Dig
  (capS capI : ℕ)
  holds : Claim → Prop
  innerTrue : Inner → Prop
namespace Parts
variable {ι} (T : Parts ι)
attribute [instance] adds
/-- A middle statement has two tuples. -/
structure Middle where (level : ℕ) (pub : T.Pub) (tuple : Bool → Written ι T.Dig) (acc : T.Claim)
/-- An inner proof in the block that the wrap's path names, or a middle proof with the claim that its verifier defers and
the tuple that is meant. -/
inductive Obj | inner (b : T.Block) (y : T.Inner) | middle (x : T.Middle) (π : T.Proof × T.Claim) (r : Bool)
/-- A statement with its witness. -/
inductive Node
  | wrap (x : T.Middle) (b : T.Block) (y : T.Inner)
  | join (x : T.Middle) (y₁ y₂ : T.Middle × T.Proof × T.Claim) (crossed : Bool)
  | outer (pub : T.Pub) (set : Finset ι) (acc : T.Claim) (ys : List (T.Middle × T.Proof × T.Claim))
/-- What the game fixes: the public values, a trapdoor for the signers `covered` with its additive map from digests to
phases, and the challenger's verdict on them. -/
structure Run where
  (pub : T.Pub) (trapdoor : Trapdoor ι κ) (phase : T.Dig →+ κ → ZMod P) (covered : Set ι) (valid : Prop)
variable {T κ P}
/-- The trapdoor does not decode the tuple. -/
def Run.refutes (r : T.Run κ P) (t : Written ι T.Dig) : Prop := ¬ Decodable r.trapdoor ⟨t.set, t.cs, t.ci, r.phase t.digest⟩
def Middle.signers (x : T.Middle) : Finset ι := (x.tuple false).set ∪ (x.tuple true).set
/-- The public values, the signers and the accumulated claim of a node's statement. -/
def Node.head : T.Node → T.Pub × Finset ι × T.Claim
  | wrap x .. | join x .. => (x.pub, x.signers, x.acc)
  | outer pub set acc _ => (pub, set, acc)
/-- A wrap copies the inner tuple. A join adds tuples, straight or crossed, on disjoint sets and within the caps. The
outer relation allows overlaps. Middle proofs have level 1 or more. -/
def Node.Holds : T.Node → Prop
  | wrap x b y => x.level = 1 ∧ x.tuple false = T.tuple b y ∧ x.tuple true = ⟨∅, 0, 0, 0⟩
  | join x y₁ y₂ crossed => (∀ y ∈ [y₁.1, y₂.1], y.level < x.level ∧ y.pub = x.pub ∧ 1 ≤ y.level) ∧ ∀ r,
      let t₁ := y₁.1.tuple r; let t₂ := y₂.1.tuple (r ^^ crossed)
      x.tuple r = ⟨t₁.set ∪ t₂.set, t₁.cs + t₂.cs, t₁.ci + t₂.ci, t₁.digest + t₂.digest⟩ ∧ Disjoint t₁.set t₂.set ∧
        t₁.cs + t₂.cs ≤ T.capS ∧ t₁.ci + t₂.ci ≤ T.capI
  | outer pub set _ ys => ∀ y ∈ ys, y.1.pub = pub ∧ y.1.signers ⊆ set ∧ 1 ≤ y.1.level
/-- Both tuples of a middle proof. -/
def both (y : T.Middle × T.Proof × T.Claim) : List T.Obj := [.middle y.1 y.2 false, .middle y.1 y.2 true]

variable (T κ P) in
/-- The tree, with the further tests `tests`. -/
def shape (tests : T.Node → Prop) : Shape where
  Run := T.Run κ P
  Obj := T.Obj
  Node := T.Node
  level | .inner .. => 0 | .middle x .. => x.level
  kids | .wrap _ b y => [.inner b y] | .join _ y₁ y₂ _ => both y₁ ++ both y₂ | .outer _ _ _ ys => ys.flatMap both
  rel w := w.Holds ∧ tests w
  tied r w := r.valid ∧ w.head.1 = r.pub ∧ ↑w.head.2.1 ⊆ r.covered ∧ r.trapdoor.capS = T.capS ∧ r.trapdoor.capI = T.capI
  accTrue w := T.holds w.head.2.2
  claimsTrue | .inner _ y => T.innerTrue y | .middle x π _ => T.holds x.acc ∧ T.holds π.2
  bad r | .inner b y => r.refutes (T.tuple b y) | .middle x _ b => r.refutes (x.tuple b)
  opens w y := ∃ x π b, y = .middle x π b ∧ ((∃ b' y', w = .wrap x b' y') ∨ ∃ y₁ y₂ c, w = .join x y₁ y₂ c)
end Parts

/-- **These relations meet the laws of the descent.** -/
def Tuples : Prop := ∀ (T : Parts ι) tests, (T.shape κ P tests).Lawful
/-- **At depth 0 the node wraps one inner proof,** whose tuple, read in the block that the wrap names, is not decodable. -/
def DepthZero : Prop := ∀ (T : Parts ι) tests o, Win (T.shape κ P tests) 0 o →
  ∃ x b y, o.node = .wrap x b y ∧ o.kid = .inner b y ∧ o.run.refutes (T.tuple b y)
end Aggregate.Descent
