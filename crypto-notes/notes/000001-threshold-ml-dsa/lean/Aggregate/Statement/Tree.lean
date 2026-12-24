import Aggregate.Statement
import Aggregate.Descent.Statement
/-! # Trees of proofs

In a tree, middle proofs verify inner or middle proofs, and digests add on the way up. `TwoLayer` covers the top of the
tree, since it asks nothing of the outer relation. `Aggregate.Descent` states the tree game, the join of digests and the
descent under an assumed extractor for each level. This file joins the two.

* `Decodes`: a decodable sum of digests that holds the planted index decodes, by division, to good digits.
* `Top`: so a win of the inner game is a win of the tree game, if the outer relation holds a node of the tree.
* `LayersAlone`: the first step of the proof that soundness of each layer does not replace the extractors.

That the built circuits enforce the relations of a tree, and the chance of a wide trapdoor for the ring digest, are stated in
`Aggregate.Trees`. -/
noncomputable section
namespace Aggregate.Tree
open Classical Common Finset Descent
variable {ι κ : Type} {P : ℕ} (T : Trapdoor ι κ) (t : Tuple ι κ P)

/-- The least and the greatest noise of a tuple. -/
def least (k : κ) : ℤ := ∑ i ∈ t.set, T.lo i k + t.ci * T.loF k
@[inherit_doc least] def most (k : κ) : ℤ := ∑ i ∈ t.set, T.hi i k + t.ci * T.hiF k
/-- Subtract the least noise, reduce, and divide by the step. -/
def divide (k : κ) : ℤ := (t.phase k - least T t k).val / T.Λ
/-- The tuple holds the planted index, its noise is narrower than the step, and each good digit `X` has `0 ≤ X` and `(X + 1) Λ ≤ P`. -/
def Readable : Prop := (∃ i ∈ t.set, T.star = some i) ∧ (∀ k, most T t k - least T t k < T.Λ) ∧
  ∀ X, T.good X → ∀ k, 0 ≤ X k ∧ (X k + 1) * T.Λ ≤ P
/-- **Decoding.** -/
def Decodes : Prop := Readable T t → Decodable T t → T.good (divide T t)

variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} (F : Form Γ D) (S : Shape) (J : ℕ)
/-- **Top.** Read the outer witness as a node with the child that covers the pair, and that child's digest as a tuple.
Let the outer relation give the node's tests, let a narrow trapdoor make a decodable tuple readable, let the good digits of a
decodable tuple give a valid signature under the form's decoder, and let bad mean not decodable. Nothing ties trapdoor and
tuple to the run, so this gives the shape of the step alone. No form is an instance here, and `Aggregate.Tree.Enters` of the
built tree is proved directly. -/
def Top : Prop := ∀ (read : F.Held → F.Candidate → Out S) (trap : F.Held → F.Candidate → Trapdoor ι κ)
    (tuple : F.Held → F.Candidate → Tuple ι κ P) (narrow : D.Trapdoor → D.Table → Prop),
  (∀ h y T₀, (h.trapdoor, T₀) ∈ D.world.support → h.table = D.shift h.place T₀ → narrow h.trapdoor T₀ → y.Passes h →
    F.place y.sub y.pair = h.place → let o := read h y; let T := trap h y; let t := tuple h y
    (S.rel o.node ∧ S.tied o.run o.node ∧ S.accTrue o.node ∧ o.kid ∈ S.kids o.node ∧ S.level o.kid ≤ J) ∧
      (Decodable T t → Readable T t) ∧
      (Decodable T t → T.good (divide T t) → Valid Γ y.pair.1 y.pair.2 (Form.decoded h.trapdoor h.table y.sub y.wit y.pair)) ∧
      (¬ Decodable T t → S.bad o.run o.kid)) →
  ∀ Z, Form.inner Z ≤ D.wide narrow + Z.wins fun h y => Win S J (read h y)

/-! ## Soundness of each layer is not enough -/
section
variable {S Pf X Y M : Type} [Fintype X] [Nonempty X] (true' : S → Prop) (V : S → Pf → Prop) (φ : X → Y) (out : S → M)
/-- An inner verifier that also accepts a preimage of the public value `y`. -/
def withDoor (y : Y) (s : S) : Pf ⊕ X → Prop | .inl π => V s π | .inr x => φ x = y
/-- **Layers alone.** The changed verifier stays sound unless `φ` is inverted. Yet each middle statement `out s` now has a
child with an accepted proof, so a middle argument that checks `out s = m` alone is sound for its language. -/
def LayersAlone : Prop :=
  (∀ P : Y → Closed (S × (Pf ⊕ X)),
    chance (do let x ← sample (unif X); let r ← P (φ x); pure (withDoor V φ (φ x) r.1 r.2 ∧ ¬ true' r.1)) ≤
      chance (do let x ← sample (unif X); let r ← P (φ x); pure (∃ π ∈ r.2.getLeft?, V r.1 π ∧ ¬ true' r.1)) +
      chance (do let x ← sample (unif X); let r ← P (φ x); pure (∃ x' ∈ r.2.getRight?, φ x' = φ x))) ∧
  ∀ x m, (∃ s π, out s = m ∧ withDoor V φ (φ x) s π) ↔ ∃ s, out s = m
end
end Aggregate.Tree
