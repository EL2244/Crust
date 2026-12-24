import Aggregate.Statement
/-! # What the inner game asks

`TwoLayer` and `ByPosition` end at the inner game. If the outer relation checks inner proofs faithfully, a winner of that
game meets a wide trapdoor, or has an accepted inner proof of a false statement, a collision of the inner hash, or a fold that
turns a false evaluation claim into a true one. The layers are free, so the terms have content only at an instance. -/
noncomputable section
namespace Aggregate
open Classical Common Form
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} (F : Form Γ D)

variable (Γ D) in
/-- The statement of an inner proof: places, a key and a message for each, and a digest. -/
structure InnerStmt where (places : Finset Place) (signer : Place → Γ.PK × Bytes) (digest : D.Value)
/-- What all parties see: the table, the salt of the set-up and the registered lists. -/
abbrev Form.Public := D.Table × F.Salt × List (F.List' × F.Salt)
variable {F} in
@[inherit_doc Form.Public] abbrev Form.Held.public (h : F.Held) : F.Public := (h.table, h.salt, h.lists)
/-- The win of the inner game. -/
def Form.Won (h : F.Held) (y : F.Candidate) : Prop := y.Passes h ∧ F.place y.sub y.pair = h.place ∧
  ¬ Valid Γ y.pair.1 y.pair.2 (decoded h.trapdoor h.table y.sub y.wit y.pair)
/-- The layer below the outer proof: the inner hash, the inner verifier, evaluation claims and the verifier of their
fold. The last four fields read a submission and a pair, and the last three also read an outer witness. They give the signers and the proof of the inner statement that covers
a pair, two inputs of the hash and one run of the fold. -/
structure Form.Layers where
  (Pf In Dig Claim Fold : Type)
  hash : In → Dig
  accepts : F.Public → InnerStmt Γ D → Pf → Prop
  holds : Claim → Prop
  folds : List Claim → Fold → Claim → Prop
  signer : F.Sub → Γ.PK × Bytes → Place → Γ.PK × Bytes
  proof : F.Candidate → Pf
  clash : F.Public → F.Candidate → In × In
  fold : F.Public → F.Candidate → List Claim × Fold × Claim
namespace Form.Layers
variable {F} (L : F.Layers)
/-- The inner statement that covers the candidate's pair, with its proof. -/
def below (y : F.Candidate) : InnerStmt Γ D × L.Pf :=
  (⟨F.cover y.sub y.pair, L.signer y.sub y.pair, F.digest y.sub y.wit y.pair⟩, L.proof y)
/-- Two inputs with one hash. -/
def Collides (x : L.In × L.In) : Prop := x.1 ≠ x.2 ∧ L.hash x.1 = L.hash x.2
/-- An accepted fold of claims, one of them false, into a true claim. -/
def Misfolds (x : List L.Claim × L.Fold × L.Claim) : Prop :=
  L.folds x.1 x.2.1 x.2.2 ∧ L.holds x.2.2 ∧ ∃ c ∈ x.1, ¬ L.holds c
/-- The outer relation means what it should: the inner statement holds the pair at its place and keeps the limit, and
the inner verifier accepts, unless the witness shows a collision or a false fold. -/
def Faithful : Prop := ∀ h (y : F.Candidate), y.Passes h → let x := (L.below y).1; let α := F.place y.sub y.pair
  α ∈ x.places ∧ x.places.card ≤ D.limit ∧ x.signer α = y.pair ∧
    (L.accepts h.public x (L.below y).2 ∨ L.Collides (L.clash h.public y) ∨ L.Misfolds (L.fold h.public y))
/-- Soundness of the inner proofs, at a planted table: the verifier accepts a digest that no valid signatures open. -/
def unsound (Z : F.Player (Option (InnerStmt Γ D × L.Pf))) : ℝ := Z.wins fun h y => L.accepts h.public y.1 y.2 ∧
  ¬ ∃ X, D.Opens h.table y.1.places y.1.digest X ∧
    ∀ β ∈ y.1.places, Valid Γ (y.1.signer β).1 (y.1.signer β).2 (F.unpack (y.1.signer β).1 (y.1.signer β).2 (X β))
/-- The three cases of a win of the inner game: the inner verifier accepts, or the witness shows a collision or a false
fold. Each includes the game's own win. That a challenger can tell the cases is a reading, with no cost counted. -/
def cases (Z : F.Player (Option F.Candidate)) : ℝ × ℝ × ℝ :=
  (Z.wins fun h y => F.Won h y ∧ L.accepts h.public (L.below y).1 (L.below y).2,
    Z.wins fun h y => F.Won h y ∧ L.Collides (L.clash h.public y), Z.wins fun h y => F.Won h y ∧ L.Misfolds (L.fold h.public y))
@[inherit_doc cases] def decided (Z : F.Player (Option F.Candidate)) : ℝ := (L.cases Z).1 + ((L.cases Z).2.1 + (L.cases Z).2.2)
end Form.Layers

/-- **Meaning.** A winner of the inner game breaks the soundness of the inner proofs, finds a collision of the inner
hash, or breaks the fold. The layers are free here, so the terms have content only at an instance. That a circuit is faithful is the premise here, and a theorem for the built circuit. -/
def Meaning (Γ : Scheme) (Place : Type) (D : DigestScheme Place) (F : Form Γ D) : Prop :=
  ∀ (L : F.Layers) Z narrow, D.Binds narrow → L.Faithful → inner Z ≤ D.wide narrow + (L.unsound (Z.map fun _ _ => L.below) +
    (Z.wins (fun h y => y.Passes h ∧ L.Collides (L.clash h.public y)) +
      Z.wins fun h y => y.Passes h ∧ L.Misfolds (L.fold h.public y)))
/-- **Three cases.** No challenger decides `unsound`, so `Meaning` explains the inner game by a stronger assumption. The
three cases assume no more than the game itself, and in the first the statement is false unless the trapdoor is wide. -/
def Splits (Γ : Scheme) (Place : Type) (D : DigestScheme Place) (F : Form Γ D) : Prop :=
  ∀ (L : F.Layers) Z, L.Faithful → inner Z ≤ L.decided Z ∧ L.decided Z ≤ 3 * inner Z ∧
    ∀ narrow, D.Binds narrow → (L.cases Z).1 ≤ D.wide narrow + L.unsound (Z.map fun _ _ => L.below)
end Aggregate
