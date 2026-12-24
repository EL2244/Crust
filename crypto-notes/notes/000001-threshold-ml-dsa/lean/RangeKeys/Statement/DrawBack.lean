import RangeKeys.Statement.Sampler
/-! # Range keys: the draw of `toBase` at the specification's sampler

Each reduction that runs `Full.toBase` draws uniform bits among those that the sampler turns into a shown vector. For a sampler of
which only the law is known (`Dealing.Fit`) that draw may be hard. At the specification's sampler, and for a vector in its range, it
has the law of the draw back of `RangeKeys.Statement.Sampler`. A shown vector is that of an honest dealer's spare lot, which each game
and each solver draws from `lotLaw`, and on the rows this law lies in the range. The bounds keep the uniform draw, and the exchange
for `back` inside a run changes no chance, since the cells are independent and each cell that a run reads has the law of `back`. No claim of this folder states
this exchange. `Cost.rangeSeeds` and
`Cost.rangeLists` run a draw back of this kind inside counted reductions. The bytes that spell the opening are left out (see the header of
`RangeKeys.Statement.Sampler`).

The hard draw comes from the layers of the proof alone, since `toBase` gets the vector from the game below it. Each solver draws that
vector itself, and vector and bits together have the law of a forward draw: bits first, then the sampler. So for one lot a solver could draw
forward at an honest dealer's cost, for any sampler. No claim carries this from one lot to a whole run of these solvers, and no bound needs it. The proof in
section 4 of `proofs/range-keys.md` has no draw back: its Game 2 draws each shown lot forward from its seed.

No claim counts the work of `back`. It reads tables of sums, which are small on the rows (`Tables`), and draws each block from an
interval (`Back`). Computed outside Lean: the tables of a row take 9 to 52 MB, and the draws of a session about `2^32` products at 25
parties and `2^34` at 128, less than its honest dealers spend. The draw is exact in expected time alone. No bound has a term for
cutting it off. If each draw takes 324 bits beyond the length of its range, so at most 451 for a block and 333 for a step of the chain, the
error of `2^75` draws stays within `2^-249`. -/
noncomputable section
namespace RangeKeys.Sampler
open Common ShortLived Classical

/-- The cell that `toBase` reads for the lot `e` with the vector `x` has the law of `back`. -/
def Backs (G : Setting) (r : Row) (n : ℕ) (e : Label G) (x : Pair) : Prop :=
  (Full.Own.law (X := dealing G r n) (.bits e x)).map Subtype.val = if e.2.2.val < G.ks then back r.s1 r.s2 x else back r.y1 r.y2 x
/-- This holds for each vector that the lot's weights can give, and so, on a row, for each vector of the lot's law. For any sampler
with the right law, a vector of the lot's law and the bits of `toBase` have the law of a forward draw. -/
def Gives : Prop :=
  (∀ (G : Setting) r n (e : Label G) x, (∃ b, (dealing G r n).shape e.2.2 b = x) → Backs G r n e x) ∧
  (∀ (G : Setting) r, G.OnRow r → ∀ n (e : Label G), ∀ x ∈ (lotLaw e.2.2).support, Backs G r n e x) ∧
  ∀ (G : Setting) (X : Full.Dealing G), X.Fit → ∀ e : Label G,
    (lotLaw e.2.2).bind (fun x => (Full.Own.law (X := X) (.bits e x)).map fun b => (x, b.1)) =
      (unif X.Bits).map fun b => (X.shape e.2.2 b, b)
end RangeKeys.Sampler
