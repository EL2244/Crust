import Pingo.Robust.Statement.Design
import Pingo.Seeds.Statement.Responses
import Pingo.Masks.Statement.Game

/-! # Robust Pingo: rows, responses and their dispute (Lemma R, and Game 5 for R1)

* `Points` is (A2) with part (a): rows are symmetric points of a value known to their owner, and weighted Shamir points of `2 f + 1` parties sum to the sum of all pieces.
* `Masked` is part (b): responses under pair masks alone are uniform until the last honest one, which shows the sum.
* `Short` is the first claim of part (c), at the bounds of Table 4, and `TieZero` the second.
* `Norms` and `Tied` are part (d): the eleven equations hold over the integers, and ties that are all zero give true cells and a true sum of responses. That each tie is zero is `Owner.Sound`
  at degree `2 f`. `Vanishes` is the step on linear forms, also over the Galois ring of Lemma I (a).
* `Priced` gives the sums 104, 130 and 103 of Game 5, and `Kept` the price `2^(-5.9)` of the kept pieces.

**Limits.** Each claim stands alone, and no game joins them. Draws are exact, masks of honest pairs are uniform, corruption is static and calls are classical. The folding of R1, with twelve levels and weights from
`h₀`, is left out. Labels `dl` and seals stand for their inputs, so collisions cost nothing here, the streams are fixed apart from the oracles, and the sizes in `Norms` are a premise. The mask of one
sketch is `Owner.Sketches` in `Statement/Tosses`. -/
noncomputable section
namespace Pingo.Robust
open Classical Function
open Finset hiding image
open Common JointTest Seeds
open Coin (Row)
open scoped ENNReal

/-! ## Rows -/
section Rows
variable {N d : ℕ} {F : Type} [Field F] (π : Places N F) (p : Sets N d → F)
/-- `F(i, l)`, at one coefficient. -/
def row (i l : Fin N) : F := ∑ U with i ∉ U.1 ∧ l ∉ U.1, π.phi U.1 (π.x i) * π.phi U.1 (π.x l) * p U
/-- `λ_i`, the weight of interpolation at 0 from the parties in `S`. -/
def weight (S : Finset (Fin N)) (i : Fin N) : F := ∏ l ∈ S.erase i, π.x l / (π.x l - π.x i)
end Rows
/-- **Rows and Shamir points.** A row is symmetric and reads only pieces that both ends hold. The rows of `i` are the points of a value known to `i`, which is its Shamir point. Over `d + 1` parties
the weighted points sum to the sum of all pieces, so the honest ones sum to it less a value that reads no hidden piece. -/
def Points : Prop := ∀ (N d : ℕ) (F : Type) [Field F] (π : Places N F) (p : Sets N d → F),
  (∀ i l, row π p i l = row π p l i ∧ ∀ p', (∀ U : Sets N d, i ∉ U.1 → l ∉ U.1 → p U = p' U) → row π p i l = row π p' i l) ∧
  (∀ i, let x := without i fun U => π.phi U.1 (π.x i) * p U; row π p i = π.point x ∧ value x = π.point p i) ∧
  ∀ S C : Finset (Fin N), #S = d + 1 → ∑ i ∈ S \ C, weight π S i * π.point p i =
    value p - ∑ i ∈ S ∩ C, weight π S i * π.point (fun U => if Hidden C U then 0 else p U) i

/-! ## Responses under pair masks -/
namespace Masked
variable {V Γ : Type} {T : ℕ} [AddCommGroup Γ]
/-- Name a label `vx` with its corrupt places and their masks, or have signer `i` respond with the value `y`. -/
inductive Call (V : Type) (T : ℕ) (Γ : Type)
  | name (v : V) (C : Finset (Fin T)) (mask : Fin T → Fin T → Γ) | respond (v : V) (i : Fin T) (y : Γ)
/-- For each label: what was named, and the values and responses so far. -/
abbrev Book (V : Type) (T : ℕ) (Γ : Type) := V → Option (Finset (Fin T) × (Fin T → Fin T → Γ) × (Fin T → Option (Γ × Γ)))
/-- A host from the rule `send` for a response. An honest signer answers once under a label. -/
def host {σ : Type} (send : σ → V → Finset (Fin T) × (Fin T → Fin T → Γ) × (Fin T → Option (Γ × Γ)) → Fin T → Γ → PMF Γ) :
    Call V T Γ → σ × Book V T Γ → PMF (Option Γ × σ × Book V T Γ)
  | .name v C mask, (t, b) => pure (none, t, if b v = none then update b v (some (C, mask, fun _ => none)) else b)
  | .respond v i y, (t, b) => (b v).elim (pure (none, t, b)) fun c => if i ∉ c.1 ∧ c.2.2 i = none then
      (send t v c i y).map fun z => (some z, t, update b v (some (c.1, c.2.1, update c.2.2 i (some (y, z))))) else pure (none, t, b)
/-- The protocol, with uniform masks of honest pairs. -/
def real (V : Type) (T : ℕ) (Γ : Type) [Fintype V] [AddCommGroup Γ] [Fintype Γ] : Env (Call V T Γ) fun _ => Option Γ :=
  ⟨_, (unif (V → Fin T → Fin T → Γ)).map (·, fun _ => none), host fun t v c i y => pure (y + pads univ (mixPairs c.1 c.2.1 (t v)) i)⟩
/-- The simulator. It reads the values at the last honest response alone, and through their sum. -/
def simulated (V : Type) (T : ℕ) (Γ : Type) [AddCommGroup Γ] [Fintype Γ] : Env (Call V T Γ) fun _ => Option Γ :=
  ⟨_, pure ((), fun _ => none), host fun _ _ c i y => if ∀ l ∉ c.1, l ≠ i → c.2.2 l ≠ none then
    pure (y + ∑ l, (c.2.2 l).elim 0 (·.1) + ∑ l ∈ c.1ᶜ, pads c.1 c.2.1 l - ∑ l, (c.2.2 l).elim 0 (·.2)) else unif Γ⟩
end Masked
/-- **Lemma R (b).** -/
def Masked : Prop := ∀ (V Γ α : Type) (T : ℕ) [Fintype V] [AddCommGroup Γ] [Fintype Γ] (A : Prog (Masked.Call V T Γ) (fun _ => Option Γ) α),
  (Masked.real V T Γ).law A = (Masked.simulated V T Γ).law A

/-! ## The bounds of R1 -/
/-- `N_y`, `N_e`, the size `m` of a coefficient of `y`, and the sum of Game 5, by row. -/
structure Limits where (y e size sum : ℕ)
def limits : List (Row × Limits) := rows.zip [⟨1020000, 529000, 16, 104⟩, ⟨765000, 434000, 15, 130⟩, ⟨669000, 399000, 15, 103⟩]
/-- The sum of squares that bound `h` reads, and its bound: ten halves of polynomials of `y`, and `e`. -/
def squares {R : Type} [CommRing R] (y : Vec 5 R) (e : Vec 6 R) (h : Fin 11) : R :=
  if h.val < 10 then ∑ t with t.val / 128 = h.val, y t ^ 2 else ∑ t, e t ^ 2
def Limits.at (L : Limits) (h : Fin 11) : ℕ := if h.val < 10 then L.y else L.e
/-- `e = w° - A y`, centred, for the centres `w°` of the cells of the image. -/
def error (A : Mat) (y : Pair) : Vec 6 ℤ := centred (summed 1 (JointTest.cells (image A y)) - A.app (modq y.1))
/-- The equations of R1, with four roots for each bound. -/
def Limits.Holds {R : Type} [CommRing R] (L : Limits) (y : Vec 5 R) (e : Vec 6 R) (root : Fin 11 → Fin 4 → R) : Prop :=
  ∀ h, 4 * squares y e h + ∑ j, root h j ^ 2 = 4 * (L.at h : R) ^ 2 + 1

/-- **Lemma R (c), the bounds.** Under a good matrix and deal, the nonce of an honest signer misses one of the eleven bounds with chance at most `11 · 2⁻¹⁷⁰`, at each string for its rotation. -/
def Short : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (L : Limits) a b d k, (Γ.row, L) ∈ limits →
  Scores.Good Γ C h d k → ∀ A, ∀ i ∈ (test Γ C h some a b).crew A, ∀ w,
  ((test Γ C h some a b).draw d k A i w).toOuterMeasure {x | ∃ b, (L.at b : ℤ) ^ 2 < squares x.2.1 (error k.1.2 x.2) b} ≤ 11 / 2 ^ 170

/-- **Lemma R (d), the norms.** Let each entry of size `m` be at most `2^(m + 64)`, as its length gives (`Relation.figures` at the size `m + 3`). Then both sides of each equation stay under `2¹⁷⁵`, so equations that
hold modulo `P` give the bounds over the integers. -/
def Norms : Prop := ∀ x ∈ limits, ∀ (y : Vec 5 ℤ) (e : Vec 6 ℤ) (root : Fin 11 → Fin 4 → ℤ), (∀ t, |y t| ≤ 2 ^ (x.2.size + 64)) → (∀ t, |e t| ≤ 2 ^ (13 + 64)) →
  (∀ h j, |root h j| ≤ 2 ^ ((if j = 0 then 21 else 11) + 64)) → (∀ h, 4 * squares y e h + ∑ j, root h j ^ 2 < 2 ^ 175) ∧
  (x.2.Holds (R := ZMod prime) (fun t => y t) (fun t => e t) (fun h j => root h j) → ∀ h, squares y e h ≤ (x.2.at h : ℤ) ^ 2)

/-! ## Ties -/
/-- **A linear form with a coefficient other than zero** vanishes at a uniform point of a finite local ring with chance at most one over the size of its residue field: `q⁻⁸` over `𝔼`, and `2⁻¹³⁰` over `𝔾`. -/
def Vanishes : Prop := ∀ (R ι : Type) [CommRing R] [IsLocalRing R] [Fintype R] [Fintype ι] (u : ι → R), u ≠ 0 →
  (unif (ι → R)).toOuterMeasure {ω | ∑ t, ω t * u t = 0} ≤ (Nat.card (IsLocalRing.ResidueField R) : ℝ≥0∞)⁻¹

section Ties
variable {V E ι κ : Type} [Field E] [Fintype ι] [Fintype κ] {T : ℕ}
/-- The weights under a label `dl`. -/
abbrev Weights (E ι κ : Type) (T : ℕ) := (ι → E) × (Fin T → κ → E)
/-- What a label `dl` fixes, with the streams: for each signer `X^a y + c λ s(i) - m` and `A y + e - w°` on its entries, the value `Γ'(0)`, the masks `r` of sketches, and the
terms of `a₀` beside the sketches. -/
structure Entered (V E ι κ : Type) (T : ℕ) where
  (response : V → Fin T → ι → E) (cell : V → Fin T → κ → E) (cover : V → Fin T → E) (sketch : V → Fin T → Fin T → E)
  sent : V → Weights E ι κ T → Fin T → E
/-- `Δᵀ_i(0)`, for the sketches `ψ`, the sent `g'` and `ϑ`. -/
def Entered.tie (D : Entered V E ι κ T) (v : V) (ω : Weights E ι κ T) (ψ : Fin T → Fin T → E) (i : Fin T) (g ϑ : E) : E :=
  ∑ t, ω.1 t * D.response v i t + pads univ (ψ + D.sketch v) i + ∑ t, ω.2 i t * D.cell v i t + ϑ * (D.cover v i - g)
/-- The calls for weights, and on a seal, which holds the label, the signer, `g'` and `a₀`. -/
abbrev Sealed.Ans {V E ι κ : Type} {T : ℕ} : V ⊕ V × Fin T × E × E → Type := Two (fun _ => Weights E ι κ T) fun _ => E
end Ties
/-- **Lemma R (c), the tie.** It is zero for a true response under the masks `M`, true cells, true sketches and the true `g'`. -/
def TieZero : Prop := ∀ (V E ι κ : Type) [Field E] [Fintype ι] [Fintype κ] (T : ℕ) (D : Entered V E ι κ T) v ω (M : Fin T → Fin T → ι → E) i ϑ,
  D.response v i = -pads univ M i → D.cell v i = 0 →
  D.tie v ω (fun j l => ∑ t, ω.1 t * M j l t - D.sketch v j l) i (D.cover v i) ϑ = 0
/-- **Lemma R (d), the ties.** The coordinator has one sketch for each pair and forms the seals. A program with `q` calls of random oracles makes all ties zero, while a cell or the sum of the
responses is false, with chance at most `(q + T + 1)/|𝔼|`. -/
def Tied : Prop := ∀ (V E ι κ : Type) [Field E] [Fintype E] [Fintype ι] [Fintype κ] (T : ℕ) (D : Entered V E ι κ T)
  (A : Prog (V ⊕ V × Fin T × E × E) (Sealed.Ans (ι := ι) (κ := κ)) (V × (Fin T → Fin T → E) × (Fin T → E))) (q : ℕ), Law.Calls (fun _ => true) A q →
  (Env.random (R := Sealed.Ans) fun | .inl _ => unif _ | .inr _ => unif E).Pr (do
    let (v, ψ, g) ← A; let ω ← call (R := Sealed.Ans) (.inl v)
    let ϑ ← each T fun i => call (R := Sealed.Ans) (.inr (v, i, g i, D.sent v ω i + pads univ ψ i))
    pure ((∀ i, D.tie v ω ψ i (g i) (ϑ i) = 0) ∧ ¬ (∑ i, D.response v i = 0 ∧ ∀ i, D.cell v i = 0))) ≤ (q + T + 1) / Fintype.card E

/-! ## The masks of R1 -/
/-- The 2,860 entries of R1 as Game 5 reads them. A step eight times that of proofs/pingo.md is the step of that file at the size `m + 3`. -/
def Limits.entry (L : Limits) (y : Vec 5 ℤ) (e : Vec 6 ℤ) (two : Bool) : Fin (5 * 256) ⊕ Fin (6 * 256) ⊕ Fin 11 × Fin 4 → Masks.Entry
  | .inl t => ⟨L.size + 3, y t, two⟩
  | .inr (.inl t) => ⟨13 + 3, e t, two⟩
  | .inr (.inr (h, j)) => ⟨(if j = 0 then 21 else 11) + 3, Squares.four (4 * ((L.at h : ℤ) ^ 2 - squares y e h) + 1) j, two⟩
/-- **The price of R1.** Entries within the bounds meet the equations with the roots of Four, lie in the range of Lemma 3 of proofs/pingo.md, and have squares
that sum to at most 104, 130 or 103 in the unit in which a proof has
305. On two kept pieces the sum is at most half of this number. -/
def Priced : Prop := ∀ x ∈ limits, ∀ (y : Vec 5 ℤ) (e : Vec 6 ℤ), (∀ h, squares y e h ≤ (x.2.at h : ℤ) ^ 2) →
  x.2.Holds y e (fun h j => (x.2.entry y e false (.inr (.inr (h, j)))).D) ∧
  ∀ two, (∀ t, |(x.2.entry y e two t).D| ≤ 2 ^ ((x.2.entry y e two t).m + 4)) ∧
    ∑ t, (x.2.entry y e two t).square ≤ (if two then x.2.sum / 2 else x.2.sum : ℝ) / 4 ^ 43
/-- **Game 5 with at most `2⁸¹` kept pieces**, in the form of `Masks.Printed`. -/
def Kept : Prop := ∀ (Q : Type) (R : Q → Type) (X : Type) (entry : X → Masks.Entry) (E : Env Q R) (p : Masks.Masking Q R X Prop)
  (N : ℕ) (total a : ℝ), 2 ≤ a → a ≤ 2 ^ 12 → N ≤ 2 ^ 81 → (∀ s ∈ E.start.support, Masks.Keeps entry E.answer p s N total) →
  (Masks.masked E fun c => (entry c).real).Pr p ≤
    Real.exp (a * (0.51 * Masks.J * total) + 2 ^ (-5.9 : ℝ)) * (Masks.masked E fun c => (entry c).ideal).Pr p ^ (1 - 1 / a)

end Pingo.Robust
