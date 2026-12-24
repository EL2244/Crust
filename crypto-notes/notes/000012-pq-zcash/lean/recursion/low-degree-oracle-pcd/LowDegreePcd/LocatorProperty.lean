import LowDegreePcd.RunTools
import LowDegreePcd.TypedSlotChains
/-! The locator property and the IOP hypothesis, as structures. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
variable {F Φ W : Type*} [Field F] [AddCommGroup Φ] [Module F Φ]
/-- e w is independent of U and all other cube points -/
def Free (e : W → Φ) (U : Submodule F Φ) (w : W) : Prop := e w ∉ U ⊔ Submodule.span F (e '' {x | x ≠ w})

/-- The locator property. Pt = query points, cube embeds the calls; sizes up to B, B'. -/
structure Locator (F Φ W Pt : Type*) [Field F] [AddCommGroup Φ] [Module F Φ] where
  ev : Pt → Φ
  cube : W → Pt
  R : Finset Pt → Finset W
  R' : Finset Pt → Finset W
  B : ℕ
  B' : ℕ
  R_mono : ∀ Q Q', Q ⊆ Q' → R Q ⊆ R Q'
  R'_mono : ∀ Q Q', Q ⊆ Q' → R' Q ⊆ R' Q'
  R_card : ∀ Q, Q.card ≤ B → (R Q).card ≤ Q.card
  R'_card : ∀ Q, Q.card ≤ B' → (R' Q).card ≤ Q.card
  R_cube : ∀ Q w, R (insert (cube w) Q) = insert w (R Q)
  free : ∀ Q J w, w ∉ R Q → w ∉ R' J → Free (fun w => ev (cube w)) (spanPts F ev Q ⊔ spanPts F ev J) w

/-- The IOP hypothesis. Coins of a round are the coin parts of its b blocks. -/
structure IOPBlocks (F Φ Y A Sym Blk Ix St Wit Cl C Pt : Type*) [Field F] [AddCommGroup Φ] [Module F Φ]
    [AddCommGroup Y] [Module F Y] [Fintype Y] [Fintype Blk] [DecidableEq Blk] (ev : Pt → Φ) where
  pI : List A
  aI : A
  enc : Ix → Word A Sym
  kap : Y → C
  V : St → Cl → Pre (Word A Sym) (Blk → C) → (Blk → C) → Prop
  tru : (Φ →ₗ[F] Y) → Cl → Prop
  Valid : (Φ →ₗ[F] Y) → Ix → St → Wit → Prop
  gates : Wit → List (Pt × (Y → Prop))
  δ : ℝ
  gate_den : ∀ c, ∀ g ∈ gates c, P g.2 ≤ δ
  Ext : Pre (Word A Sym) (Blk → C) → Wit
  u : ℕ
  J : Pre (Word A Sym) (Blk → C) → Finset Pt
  J_card : ∀ p, (J p).card ≤ u
  Bad : (Φ →ₗ[F] Y) → Pre (Word A Sym) (Blk → C) → (Blk → C) → Prop
  Bad_meas : ∀ p f g, Agree (spanPts F ev (J p)) f g → ∀ ρ, Bad f p ρ → Bad g p ρ
  ε : ℝ
  Bad_den : ∀ f p, P (fun y : Blk → Y => Bad f p (kap ∘ y)) ≤ ε
  sound : ∀ f ix x z p' p ρ, V x z p' ρ → Pre.Rel Word.Sub p' p →
    (∀ pos s, enc ix pos = some s → p.first (pI ++ aI :: pos) = some s) →
    Clean1 (Bad f) p → ¬ Bad f p ρ → tru f z →
    Valid f ix x (Ext p) ∧ ∀ g ∈ gates (Ext p), g.2 (f (ev g.1))
  /-- J p lies in a set of ≤ u' points fixed by the previous round and its coins, or by the
  subtree under an opened tree slot of the current message -/
  u' : ℕ
  tree : A → Prop
  Jc : Pre (Word A Sym) (Blk → C) → (Blk → C) → Finset Pt
  Jt : A → Word A Sym → Finset Pt
  Jc_card : ∀ p ρ, (Jc p ρ).card ≤ u'
  Jt_card : ∀ t m, (Jt t m).card ≤ u'
  lag : ∀ p, J p = ∅ ∨ (∃ p0 ρ m, p = .next p0 ρ m ∧ J p ⊆ Jc p0 ρ) ∨
    ∃ t, tree t ∧ (p.top [t]).isSome ∧ J p ⊆ Jt t fun pos => p.top (t :: pos)
end LowDegreeOracle
