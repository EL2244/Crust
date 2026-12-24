import Cost.Proof.Range.Certs
import Cost.Statement.RangeSeeds
/-! # Seeds and scores on the machine: the parts of the proof -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Circuit Shape
open RangeKeys.Sampler (Blocks dealing)
end Cost.Range

namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function Circuit Shape
open RangeKeys.Sampler (Blocks dealing)
open Cost.Nilas (lib Little)
open Data (code)
variable {F : Form} {G : Setting} {X : Full.Dealing G} {k : ℕ}

/-! ## The layer for seeds and scores -/
/-- The draw of blocks for a vector, on (the tables, the code of the lot and the vector). -/
def BackCode (F : Form) : Prop := ∃ (tabs : Val → Prop) (start c : Code), start.size ≤ 2 ^ 17 ∧ c.size ≤ 2 ^ 16 ∧ (∀ v, Ev lib v () (fun _ w => tabs w) start (2 ^ 47)) ∧
  ∀ (Q : Type) (R : Q → Type) (J : Port Q R) (V : View F) k (e : Label V.G) x w, tabs w → Little 24 x → Ex lib 0 J (pair w (code (e.2.2, x)))
    (sample ((Full.Own.law (X := dealing V.G F.r k) (.bits e x)).map Subtype.val)) (asCode (α := Blocks)) c (2 ^ 38)
/-- A point of `G_draw`, under the code that it has among the further oracles. -/
structure Draw (G : Setting) where (e : Label G) (σ : Fin 17 → Fq)
instance : Data (Draw G) := ⟨fun z => code (3, z.e, z.σ)⟩
abbrev Under (G : Setting) := Two (Move.Reply (G := G)) fun _ : Draw G => Blocks × (Fin 17 → Fq)
abbrev Drawn (G : Setting) (X : Full.Dealing G) := (z : Full.Own G X) → Option z.Ans
/-- The oracles of `toBase`: `G_draw` goes below, and the others are drawn and kept. -/
def held {r} : (z : Move G ⊕ Full.Own G (dealing G r k)) → Drawn G (dealing G r k) →
    Prog (Move G ⊕ Draw G) (Under G) (Two Move.Reply Full.Own.Ans z × Drawn G (dealing G r k))
  | .inl m, T => (·, T) <$> call (R := Under G) (.inl m)
  | .inr (.draw e σ), T => (·, T) <$> call (R := Under G) (.inr ⟨e, σ⟩)
  | .inr z, T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample (Full.Own.law z)) fun v => pure (v, T)
abbrev Noted (G : Setting) (X : Full.Dealing G) := Full.Notes G X × Drawn G X
/-- The layer, with the relation `S` on its states. -/
def layer {r} (E : Fin G.f ↪ Party G) (S : Rep (Noted G (dealing G r k))) : Plays ((Rho × Mat) × Keys G) (Full.Move G (dealing G r k)) Full.Move.Reply (Forgery G)
    ((Rho × Mat) × Keys G) (Move G ⊕ Draw G) (Under G) (Forgery G) where
  σ := Noted G (dealing G r k)
  first i := pure (i, ⟨fun _ _ => none, fun _ _ => none, ∅, fun _ => none⟩, fun _ => none)
  host x s := (fun y => (y.1.1, y.1.2, y.2)) <$> (Full.plays E x s.1).serve held s.2
  last f _ := pure f
  S := S
/-- The cell of a seed: the answer of `G_draw` that is set there. -/
def seedAt {r} (u : Full.Shown G (dealing G r k)) (y : Label G × (Fin 17 → Fq)) : Option (Blocks × (Fin 17 → Fq)) := ((u y.1).filter (·.1 = y.2)).map (·.2)
def seeds {r} (K : Keying G) : Rep (Full.Shown G (dealing G r k)) := fun u t => (∀ y, t.get (K.key y).path = code (seedAt u y)) ∧ ∀ key : Val, seeded.Holds (t.get key.path)
def Fit (W : ℕ) (y : Full.Move G X) : Prop := Neat y ∧ (code y).size ≤ W
/-- The price of the move that a move sends below. -/
def sends (f : Move G → ℕ) : Full.Move G X → ℕ | .base x => f x | .seeds κ l => f (.ask κ l .spares) | _ => 0
/-- The layer as code, over any solver whose moves take `f` steps and whose values have `b` bits. -/
def LayerCode (F : Form) : Prop := ∀ (V : View F) [Data V.Γ.Sig] [Data V.Γ.PK] (E : Fin V.G.f ↪ Party V.G) (K : Keying V.G), ∀ k ≤ 16, ∃ (S : Rep (Noted V.G (dealing V.G F.r k))) (N : Reduction),
  N.size ≤ 2 ^ 19 ∧ (∀ s w, S s w → ∃ t rest, w = pair t rest ∧ seeds K s.1.shown t) ∧ ∀ W b f τ ζ, wide F ≤ b → (∀ i : (Rho × Mat) × Keys V.G, (code i).size ≤ b) →
    Over (movePort (fun _ : Draw V.G => Blocks × (Fin 17 → Fq)) Move.isHash (Range.Fit W) Shows b f τ ζ) N (layer E S) Full.Move.isHash (Fit W) (fun _ _ => True)
      (.node (.table (num 0) seeded) (known (num 0))) ⟨2 ^ 47 + 2 ^ 30, b, 0, (F.N * F.Λ + 1) * 2 ^ 23⟩ 1
      (fun y => sends f y + F.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * W + if isSeeds y then F.N * F.Λ * 2 ^ 39 else 0) (fun _ => 10) Eq fun s => #{e | s.1.shown e ≠ none} * 2 ^ 22 + 1
/-- With its drawn values in the state and `G_draw` aside, the layer is `toBase`. -/
def LayerLaw : Prop := ∀ (G : Setting) r k (E : Fin G.f ↪ Party G) S (A : Full.Adversary G (dealing G r k)) i,
  Ladder.Same (Full.toBase E A i) (aside (V := Move.Reply) (fun _ : Draw G => unif (Blocks × (Fin 17 → Fq))) ((layer E S).run A i))
end Cost.Range.Seeds
