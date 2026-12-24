import Refine.RangeKeys.Statement.Game
import RangeKeys.Statement.Sampler
/-!
# The code's sampler is the specification's on reordered bytes

D is the value of the game's table at a draw point. The code reads it polynomial by polynomial, then weight by weight, and
RangeKeys.Sampler.dealing holds the blocks coefficient by coefficient. For each row and kind of lot, a one-to-one map of
places among the first 200,704 bytes turns the one into the other (Reorders). So the reduction's draw of bytes for a shown
vector is the draw back of RangeKeys.Sampler.Back at these places, with uniform bytes elsewhere (Serves). Refines and
Carried tie Setting.sam to the translated call. In the crate's stream the opening follows the bytes that the sampler reads,
so a draw of the whole stream also needs a draw back of the opening, which no claim gives. Lean does not count these draws.
-/
noncomputable section
namespace Refine.RangeKeys.Code

variable (Y : Setting)
/-- The weights of lot a in the specification's row. -/
def Setting.rowWeights (a : ℕ) : List ℕ × List ℕ := if a < Y.G.ks then (Y.row.s1, Y.row.s2) else (Y.row.y1, Y.row.y2)
/-- The row is listed, and the Rust row holds it. -/
def Setting.Listed : Prop := Y.row ∈ ShortLived.rows ∧ Refine.Nilas.RowIs Y.w Y.row
abbrev Spots := (Fin (5 * 256) × Fin 5 × Fin 16) ⊕ (Fin (6 * 256) × Fin 4 × Fin 16)
/-- Where byte b of block j of coefficient i lies: a block with a weight where the code reads it, and the others after all
of these. -/
def Setting.spot (a : ℕ) : Spots → ℕ
  | .inl (i, j, b) => let u := (Y.rowWeights a).1.length; let u' := (Y.rowWeights a).2.length
    if j.val < u then 4096 * u * (i / 256) + 4096 * j + 16 * (i % 256) + b
    else 4096 * u * 5 + 4096 * u' * 6 + 16 * (i * (5 - u) + (j - u)) + b
  | .inr (i, j, b) => let u := (Y.rowWeights a).1.length; let u' := (Y.rowWeights a).2.length
    if j.val < u' then 4096 * u * 5 + 4096 * u' * (i / 256) + 4096 * j + 16 * (i % 256) + b
    else 4096 * u * 5 + 4096 * u' * 6 + 16 * 1280 * (5 - u) + 16 * (i * (4 - u') + (j - u')) + b
/-- **The code's sampler, on reordered bytes.** No two blocks share a byte, and the code's vector is that of the
specification's sampler on the blocks that the places give. -/
def Reorders : Prop := ∀ Y : Setting, Y.Listed → ∀ a : Fin Y.G.Λ, ∃ p : Spots → Fin 270336, Function.Injective p ∧
  (∀ z, (p z).val = Y.spot a.val z) ∧ ∀ D, Y.sam a D =
    (_root_.RangeKeys.Sampler.dealing Y.G Y.row 8).shape a (fun i j b => D (p (.inl (i, j, b))), fun i j b => D (p (.inr (i, j, b))))
/-- The blocks as bytes at their spots. -/
def spread (b : _root_.RangeKeys.Sampler.Blocks) : Spots → Fin 256 :=
  Sum.elim (fun z => b.1 z.1 z.2.1 z.2.2) fun z => b.2 z.1 z.2.1 z.2.2
open Common Bridge _root_.RangeKeys in
/-- **The draw back serves the code's sampler.** For each vector that the lot can give, the uniform draw of toBase has the
law of the draw back, written at the places over uniform bytes. -/
def Serves : Prop := ∀ Y : Setting, Y.Listed → ∀ (e : Label Y.G) (x : Pair), let a : Fin Y.G.Λ := e.2.2; (∃ D, Y.sam a D = x) →
  ∃ p : Spots → Fin 270336, (∀ z, (p z).val = Y.spot a.val z) ∧
    PMF.map (β := Bits) Subtype.val (Full.Own.law (X := eight Y.sam) (.bits e x)) =
      (Sampler.back (Y.rowWeights a.val).1 (Y.rowWeights a.val).2 x).bind fun b => (unif Bits).map (Function.extend p (spread b))

end Refine.RangeKeys.Code
