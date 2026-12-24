import Pingo.Statement.Exact
import Pingo.Squares.Statement.Scan

/-! # Robust Pingo: shells with two ends (steps 5 and 8)

Shell 0 begins at the quantile `2⁻⁸⁶` of the chi distribution from below, and the shells are cut from the distribution between both ends. The
equations (R3) and (R4) bound rank and radius by both ends of the named shell. `Latent` is Lemma 7 (a) at `e_c = (1 - 2⁻⁸⁵)⁻¹`, `Ends` gives the
printed integers, `Sound` is Lemma 2 (a) for the new equations, and `Served` and `Filled` are the parts of Lemma 2 (b) that change.

**Model.** Exact draws in real arithmetic, as in `Scores/Statement/Shells`. Scan runs with 98 tries, as in specs/pingo-robust.md. The integer program Latent, Lemma F, the folding with its further
place and its weights from `h₀`, and the chance that an honest proof misses a length are left out. -/
noncomputable section
namespace Pingo.Robust
open Classical Finset MeasureTheory ProbabilityTheory
open Common Coin Relation JointTest Scores

/-- The radius at which shell `l` begins: `q_(l-1)` of proofs/pingo-robust.md. -/
def edge (l : ℕ) : ℝ := sInf {r | 0 ≤ r ∧ tail 257 r ≤ cut + (1 - 2 * cut) * chance l}
/-- `e_c`. -/
def cutFactor : ℝ := (1 - 2⁻¹ ^ 85)⁻¹
/-- The radius within shell `l`. -/
def within (l : ℕ) : Measure ℝ := (Glaze.chiLaw 257)[|Set.Ioc (edge l) (edge (l + 1))]
/-- The latent `g = ϱ O â` of an honest signer, for the rotation `O` and the shift `σ` of its toss. -/
def latent (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (σ : ℤ) : Measure (Glaze.Vec 257) :=
  shift.toMeasure.bind fun u => ((within (shell (rank u σ))).prod (Glaze.sphereLaw 257)).map fun x => x.1 • O x.2
/-- The lower ends in (R4). -/
def lows : ℕ → ℕ | 0 => 37657 | l + 1 => ends l - 1

section Equations
variable {R : Type} [CommRing R] (r : Row) (P : Relation.Public) (s : Shared R)
/-- `Σ e_l M p_(l+1)` and `Σ e_l ⌊2¹² q_(l-1)⌋`, the lower ends of the named shell. -/
def firstRank : R := ∑ l : Fin 16, s.e l * start (l + 1)
def firstRadius : R := ∑ l : Fin 16, s.e l * lows l
/-- The left sides. All but two are those of proofs/pingo.md. -/
def left : Rule → R
  | .r3 => 4 * ((s.rank P - firstRank s) * (s.lastRank - s.rank P)) + 1
  | .r4 => 4 * ((s.later .radius - firstRadius s) * (s.lastRadius - s.later .radius)) + 1
  | ρ => Relation.left r P s ρ
/-- All 37 equations hold. -/
def Holds : Prop := ∀ ρ, left r P s ρ = right r P s ρ
end Equations
/-- The integer scores that the new equations allow. -/
def allowed (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ) (x : Option Early) : Set ℤ :=
  {n | ∃ (s : Shared ℤ) (o : Score), x = some s.early ∧ Holds r ⟨c, M, σ, o⟩ s ∧ |s.later .z| ≤ rest ∧ s.score ⟨c, M, σ, o⟩ = n}

/-- **Lemma 7 (a) with both cuts.** The latent is the standard normal vector given that its length lies between both ends. -/
def Latent : Prop := tail 257 (edge 0) = 1 - cut ∧ tail 257 (edge 16) = cut ∧ ∀ O σ, IsProbabilityMeasure (latent O σ) ∧
  latent O σ = ENNReal.ofReal cutFactor • (stdGaussian (Glaze.Vec 257)).restrict {g | edge 0 < ‖g‖ ∧ ‖g‖ ≤ edge 16}

/-- **The printed integers are the ends**, rounded outward at twelve bits. The upper ones are those of proofs/pingo-fixed.md. -/
def Ends : Prop := ∀ l < 16, ⌊2 ^ 12 * edge l⌋ = lows l ∧ ⌈2 ^ 12 * edge (l + 1)⌉ = ends l

/-- **Lemma 2 (a) for the new equations.** Under the premises of `Relation.Sound`, equations that hold modulo the prime hold over the integers,
name the shell of the rank itself and put the radius between its ends. A score that they allow is allowed by the equations of proofs/pingo.md. -/
def Sound : Prop := (∀ (r : Row) (P : Relation.Public) (i : Fin r.T) (b : Fin 13 → Sets r.T r.f → Bool) (p : Shared (Sets r.T r.f → ℤ)) (v : Sent),
    Tuned r → P.Ranged → p.Pieces i b → v.Lengths r → Holds r P ((values i p v).map (Int.cast : ℤ → ZMod prime)) →
    let s := values i p v
    Holds r P s ∧ ((s.score P : ℤ) : Score) = P.sent + mask i b ∧ s.score P ∈ allowed r P.c P.matrix P.shift (some s.early) ∧
    ∃ l : Fin 16, Names s l ∧ l.val = shell (rank (s.leaf .u) P.shift) ∧ lows l ≤ s.later .radius ∧ s.later .radius ≤ ends l) ∧
  ∀ r c M σ x, Tuned r → allowed r c M σ x ⊆ Relation.allowed r c M σ x

/-- **The searches for squares end on all new values.** A rank lies between the ends of its shell, and so does an honest radius, rounded to
twelve bits. Four serves (R3), and Scan with 98 tries serves (R4). -/
def Served : Prop := (∀ x : ℤ, 0 ≤ x → x < ranks → let l := shell x; let n := 4 * ((x - start (l + 1)) * (start l - 1 - x)) + 1
    start (l + 1) ≤ x ∧ x ≤ start l - 1 ∧ Squares.Roots (Squares.four n) n) ∧
  ∀ l < 16, (∀ ϱ ∈ Set.Ioc (edge l) (edge (l + 1)), ∀ x : ℤ, |x - 2 ^ 12 * ϱ| < 1 → lows l ≤ x ∧ x ≤ ends l) ∧
    ∀ x : ℤ, lows l ≤ x → x ≤ ends l → let n := 4 * ((x - lows l) * (ends l - x)) + 1; Squares.Roots (Squares.scan n 34 98) n

/-- The program Entries with the roots of the new equations. -/
def filled (x : Squares.Secrets) (r : Row) (P : Relation.Public) : Shared ℤ := { x.filled r P with later := fun
  | .root3 j => Squares.four (4 * ((x.rank P - start (x.shell P + 1)) * (start (x.shell P) - 1 - x.rank P)) + 1) j
  | .root4 j => Squares.scan (4 * ((x.radius - lows (x.shell P)) * (ends (x.shell P) - x.radius)) + 1) 34 98 j
  | u => x.later r P u }
/-- **Honest entries meet the new equations and Table 2**, under the premises of `Squares.Meets` and `Squares.Sizes` and with the radius at or above the lower end of its shell. -/
def Filled : Prop := ∀ (r : Row) (P : Relation.Public) (x : Squares.Secrets), x.Honest r P → x.Passes r P → lows (x.shell P) ≤ x.radius →
  (dev r ≤ 0.17 → Holds r P (filled x r P) ∧ (filled x r P).score P = x.n) ∧
  ∀ O known, Tuned r → Near Squares.close P.matrix O → (∀ t, |x.a t| ≤ 2 ^ 13) → Squares.Known known x.sums → Squares.Table known (filled x r P)

end Pingo.Robust
