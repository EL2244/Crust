import Pingo.Folding.Prime

/-! # Pingo: what a value from seeds is

Lemma 1 of the proof, the weights of interpolation, and the pieces in the field.

* The points of a value lie on one polynomial of degree `f` (`OnePolynomial`, `HonestPoints`, `KnownTo`), and public affine
  maps and maps of fields keep this (`Affine`, `Entry`, `Mapped`). More than `d` points fix a value of degree `d` (`Determined`).
  A point at a corrupt place reads no hidden set (`CorruptPoint`).
* Each set seed has an honest holder, and the hidden sets are counted (`Holders`, `HiddenCount`).
* The weighted points of a product sum to the product of the values once `T ≥ 2 f + 1` (`Interpolates`, `Products`).
* A piece in the field is 255 bits reduced modulo the prime (`FieldPiece`), and a coefficient of a mask or lock is 80 bits reduced
  modulo `q` (`VectorMoment`).

**Premises.** That honest holders of a set hold one seed, and so read one piece, is the premise of `HonestPoints` (property K1
of key generation). That seeds of groups with no corrupt member are uniform and unseen (K3), and that the game knows
the other seeds, is no claim of this file. Part (d) of Lemma 1 is that premise for groups of two. Only groups of at most
`g = N - T' + 1` parties have a seed, so set seeds exist under the condition `T - f ≤ g` of `proofs/pingo.md` on a row, which no claim here
reads. `Shares` on `d` places or fewer says nothing, so `HonestPoints` fixes the value only together with `Holders` and
`Determined`. -/
noncomputable section
namespace Pingo.Seeds
open Finset Function Classical Common
open scoped Polynomial ENNReal

section Definitions
variable {N T f : ℕ} {F : Type} [Field F]

/-- The polynomial `∑ φ_U x_U` of a list of pieces. -/
def poly (π : Places T F) (p : Sets T f → F) : F[X] :=
  ∑ U, Polynomial.C (p U) * ∏ u ∈ U.1, Polynomial.C (π.x u)⁻¹ * (Polynomial.C (π.x u) - Polynomial.X)

/-- The point of signer `j` of a masked entry: `v + x₀ - r(j)`, for the sent value `v`, the centre `x₀` and the integer pieces
`r` of a mask that is known to the owner `i`. -/
def entry (π : Places T F) (v x₀ : ℤ) (i : Fin T) (r : Sets T f → ℤ) (j : Fin T) : F :=
  v + x₀ - π.point (without i fun U => (r U : F)) j

/-- The parties that hold the seed of `U`, when `S` lists the signers among `N` parties. -/
def group (S : Fin T ↪ Fin N) (U : Sets T f) : Finset (Fin N) := U.1ᶜ.map S

/-- The places of the corrupt signers. -/
def within (S : Fin T ↪ Fin N) (C : Finset (Fin N)) : Finset (Fin T) := {j | S j ∈ C}

/-- The same places in a larger field, as for the engine's two fields of characteristic 2. -/
def _root_.Pingo.Places.map {K : Type} [Field K] (π : Places T F) (φ : F →+* K) : Places T K :=
  ⟨fun j => φ (π.x j), φ.injective.comp π.inj, fun j => (map_ne_zero φ).2 (π.ne j)⟩

/-- The distribution of a piece that is read by `fe` from a uniform string. -/
def piece {B F : Type} [Fintype B] [Nonempty B] (fe : B → F) : PMF F := (unif B).map fe

/-- Strings of 255 bits, read as numbers. -/
abbrev Bits := Fin (2 ^ 255)

/-- A piece in the field of the check: 255 bits of a stream, reduced modulo the prime. -/
def reduced (s : Bits) : ZMod prime := (s.val : ZMod prime)

/-- A mask or lock: 1,280 numbers of 80 bits from a stream, each reduced modulo `q`. -/
def vector (s : Vec 5 (Fin (2 ^ 80))) : Vec 5 Fq := fun i => ((s i).val : Fq)
end Definitions

/-- **All points of a value lie on one polynomial** of degree at most `f` with the value at 0. -/
def OnePolynomial : Prop := ∀ (T f : ℕ) (F : Type) [Field F] (π : Places T F) (p : Sets T f → F),
  (poly π p).degree ≤ f ∧ (poly π p).eval 0 = value p ∧ (∀ j, (poly π p).eval (π.x j) = π.point p j) ∧
  π.Shares univ f (π.point p) (value p)

/-- **Lemma 1 (a).** Let each signer `j` read its own copy `q j` of the pieces, and let the copies of honest holders agree with
one list `p`. Then the honest points are those of `p`, and they lie on one polynomial of degree at most `f` with the value of `p`
at 0. -/
def HonestPoints : Prop := ∀ (T f : ℕ) (F : Type) [Field F] (π : Places T F) (C : Finset (Fin T))
  (q : Fin T → Sets T f → F) (p : Sets T f → F), (∀ j ∉ C, ∀ U : Sets T f, j ∉ U.1 → q j U = p U) →
  (∀ j ∉ C, π.point (q j) j = π.point p j) ∧ π.Shares Cᶜ f (fun j => π.point (q j) j) (value p)

/-- **A value known to `i`** is shared in the same way, and it reads only pieces that `i` holds. -/
def KnownTo : Prop := ∀ (T f : ℕ) (F : Type) [Field F] (π : Places T F) (i : Fin T) (p : Sets T f → F),
  π.Shares univ f (π.point (without i p)) (value (without i p)) ∧
  ∀ p' : Sets T f → F, (∀ U : Sets T f, i ∉ U.1 → p U = p' U) → without i p = without i p'

/-- **Sums, public multiples and public constants keep a sharing**, and a point is linear in the pieces. -/
def Affine : Prop := ∀ (T : ℕ) (F ι : Type) [Field F] (π : Places T F) (s : Finset ι) (c : ι → F),
  (∀ (S : Finset (Fin T)) (d : ℕ) (a : F) (y : ι → Fin T → F) (v : ι → F), (∀ k ∈ s, π.Shares S d (y k) (v k)) →
    π.Shares S d (fun j => a + ∑ k ∈ s, c k * y k j) (a + ∑ k ∈ s, c k * v k)) ∧
  ∀ (f : ℕ) (p : ι → Sets T f → F) (j : Fin T),
    π.point (fun U => ∑ k ∈ s, c k * p k U) j = ∑ k ∈ s, c k * π.point (p k) j

/-- **More than `d` points fix the value.** With `d` points or fewer a sharing of degree `d` says nothing. -/
def Determined : Prop := ∀ (T : ℕ) (F : Type) [Field F] (π : Places T F) (S : Finset (Fin T)) (d : ℕ) (y : Fin T → F) (v v' : F),
  d < #S → π.Shares S d y v → π.Shares S d y v' → v = v'

/-- **A map of fields keeps points, weights and sharings.** -/
def Mapped : Prop := ∀ (T : ℕ) (F K : Type) [Field F] [Field K] (π : Places T F) (φ : F →+* K),
  (∀ (f : ℕ) (p : Sets T f → F) (j : Fin T), (π.map φ).point (fun U => φ (p U)) j = φ (π.point p j)) ∧
  (∀ j, (π.map φ).weight j = φ (π.weight j)) ∧
  ∀ (S : Finset (Fin T)) (d : ℕ) (y : Fin T → F) (v : F), π.Shares S d y v → (π.map φ).Shares S d (fun j => φ (y j)) (φ v)

/-- **A masked entry is shared.** For each sent value `v`, the points `v + x₀ - r(j)` share the integer `v + x₀ - r`, read in the
field. An owner that sends `v = x - x₀ + r` so shares its entry `x`. -/
def Entry : Prop := ∀ (T f : ℕ) (F : Type) [Field F] (π : Places T F) (v x₀ : ℤ) (i : Fin T) (r : Sets T f → ℤ),
  π.Shares univ f (entry π v x₀ i r) ((v + x₀ - value (without i r) : ℤ) : F)

/-- **A point at a corrupt place reads no hidden set**, and neither does a value that is known to a corrupt signer. -/
def CorruptPoint : Prop := ∀ (T f : ℕ) (F : Type) [Field F] (π : Places T F) (C : Finset (Fin T))
  (p p' : Sets T f → F), (∀ U, ¬ Hidden C U → p U = p' U) →
  ∀ j ∈ C, π.point p j = π.point p' j ∧ without j p = without j p'

/-- **Lemma 1 (b), and the first clause of (c).** With `T ≥ 2 f + 1` signers and at most `f` corrupt parties among all `N`, a
set seed has `T - f > f` holders, one of them honest, and its set is hidden exactly if no holder is corrupt. -/
def Holders : Prop := ∀ (N T f : ℕ) (S : Fin T ↪ Fin N) (C : Finset (Fin N)), 2 * f + 1 ≤ T → #C ≤ f →
  #(within S C) ≤ f ∧ ∀ U : Sets T f, #(group S U) = T - f ∧ f < #(group S U) ∧ (∃ a ∈ group S U, a ∉ C) ∧
    (Hidden (within S C) U ↔ Disjoint (group S U) C)

/-- **The counts of Lemma 1 (c).** A value known to `i` has `n₀ = (T - 1 choose f)` pieces. With `f'` corrupt signers and `i`
honest, `(T - 1 - f' choose f - f')` of them are hidden: at least one, and at least two if `f' < f`. -/
def HiddenCount : Prop := ∀ (T f : ℕ) (i : Fin T), #{U : Sets T f | i ∉ U.1} = (T - 1).choose f ∧
  ∀ C : Finset (Fin T), 2 * f + 1 ≤ T → #C ≤ f → i ∉ C →
    #{U : Sets T f | Hidden C U ∧ i ∉ U.1} = (T - 1 - #C).choose (f - #C) ∧
    1 ≤ #{U : Sets T f | Hidden C U ∧ i ∉ U.1} ∧ (#C < f → 2 ≤ #{U : Sets T f | Hidden C U ∧ i ∉ U.1})

/-- **The weights interpolate** each polynomial of degree at most `T - 1` at 0. -/
def Interpolates : Prop := ∀ (T : ℕ) (F : Type) [Field F] (π : Places T F) (g : F[X]), g.degree < T →
  ∑ j, π.weight j * g.eval (π.x j) = g.eval 0

/-- **Products.** With `T ≥ 2 f + 1`, the weighted products of the points of two shared values sum to the product of the
values. -/
def Products : Prop := ∀ (T f : ℕ) (F : Type) [Field F] (π : Places T F) (y y' : Fin T → F) (v v' : F),
  2 * f + 1 ≤ T → π.Shares univ f y v → π.Shares univ f y' v' → ∑ j, π.weight j * (y j * y' j) = v * v'

/-- **A piece in the field** is within `19 · 2⁻²⁵⁵` of uniform, and each value has mass at most `2⁻²⁵⁴`. -/
def FieldPiece : Prop :=
  statDist (piece reduced) (unif (ZMod prime)) ≤ 19 / 2 ^ 255 ∧ ∀ x, piece reduced x ≤ 1 / 2 ^ 254

/-- **A mask or lock against a uniform vector.** The logarithm of the Rényi divergence of order `2¹⁴` is at most `1280 · 2^{-105.1}`
nats, the price that Game 6 of the proof pays. A statistical distance would be too large over `2⁶⁴` blocks. -/
def VectorMoment : Prop :=
  renyi (2 ^ 14) (piece vector) (unif (Vec 5 Fq)) ≤ .ofReal (Real.exp ((2 ^ 14 - 1) * (1280 * 2 ^ (-105.1 : ℝ))))

end Pingo.Seeds
