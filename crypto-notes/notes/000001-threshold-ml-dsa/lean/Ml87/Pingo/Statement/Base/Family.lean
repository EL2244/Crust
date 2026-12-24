import Ml87.Pingo.Statement.Base.Cheaters
import Ml87.Pingo.Statement.Steer
import Ml87.Glaze.JointTest.Statement.Held
import Ml87.Glaze.Pingo.Scores.Proof.TwistSpec
-- A copy of parts of `Pingo.Statement.Protocol` and `Exact`, and of `Scores.Statement.Meets` and `Twist`, in the shape of ML-DSA-87.
/-! # Parts, strings under the label twist, and what a cheater can prove

`Family` keeps the fields of the source that the game on attempts reads, and takes the bits of a cell beside them. `Handed` drops two fields that no claim here reads. -/
noncomputable section
namespace Pingo
open Classical Finset Function MeasureTheory ProbabilityTheory
open Common Coin Relation JointTest
open scoped ENNReal

/-- The sets of `f` parties among `T`. -/
abbrev Sets (T f : ℕ) := {U : Finset (Fin T) // #U = f}
/-- A nonce, with its fifteen polynomials in a row. -/
abbrev Nonce := Fin (15 * 256) → ℤ
abbrev Challenge := Fin 256 → ℤ
/-- What a string under the label twist gives: the shift of the rank, the exact rotation, the integer matrix of the relation,
and the test for a void rotation. -/
structure Twists where
  (W : Type) [finite : Fintype W] [some : Nonempty W]
  (shift : W → ℤ) (turn : W → Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (matrix : W → Fin 257 → Fin 257 → ℤ) (void : W → Prop)
attribute [instance] Twists.finite Twists.some
/-- What a party holds for one active set: the first part of its share modulo `q`, its rest, and `κ`. -/
structure Part where (share : Vec 7 Fq) (rest : Fin 15 → Fin 256 → ℝ) (kappa : Fin 128 → ℤ)
/-- The public description of a design: the row, the bits of a cell, the strings, the type of further public values of a deal, and the rules of steering. -/
structure Family where
  row : Row
  bits : ℕ
  tw : Twists
  X : Type
  rules : Ml87.Pingo.Rules bits
abbrev Party (Γ : Family) := Fin Γ.row.N
/-- Line 4 of Direction: the direction at 80 bits, times `2¹³` and rounded by one word of 32 bits for each coefficient. -/
def Squares.rounded (hat : Fin 257 → ℤ) (w : Fin 257 → Fin (2 ^ 32)) (t : Fin 257) : ℤ := (hat t / 2 ^ 35 + (w t).val) / 2 ^ 32
/-- The distribution of `a`. -/
def Squares.direction (hat : Fin 257 → ℤ) : PMF (Fin 257 → ℤ) := Squares.rounded hat <$> unif (Fin 257 → Fin (2 ^ 32))
/-- The rotation of an attempt, and the distribution of its direction and radius. -/
abbrev Held := (Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) × Measure (Glaze.Vec 257 × ℝ)
/-- The radius within shell `l`. -/
def radiusLaw (l : ℕ) : Measure ℝ := (Glaze.chiLaw 257)[|Set.Ioc (max 8 (Scores.edge 257 l)) (Scores.reach 257 l)]
/-- The latent `g = ϱ O â`. -/
def latentOf (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (x : Glaze.Vec 257 × ℝ) : Glaze.Vec 257 := x.2 • O x.1
variable (Γ : Family) (C : Finset (Party Γ))
/-- An active set. -/
abbrev Team := {A : Finset (Party Γ) // #A = Γ.row.active}
/-- What the dealer draws beside the key. -/
abbrev Dealt := Γ.X × (Party Γ → Finset (Party Γ) → Part)
/-- A rest as a pair. -/
def Part.pair (x : Part) : RealPair := parts fun i => x.rest i.divNat i.modNat
/-- What the proof hands to the adversary of a deal, when the parties in `C` are corrupt, and what it gives. -/
structure Handed where
  Open : Type
  seen : Dealt Γ → Open
  /-- The parts of the corrupt parties. -/
  part : Open → Party Γ → Finset (Party Γ) → Part
  /-- The rests of the honest members of a team sum to the key plus this vector. -/
  rests : Open → Team Γ → RealPair
section Test
variable {Γ C} (A : Team Γ) (e : Party Γ → Option Early) (ω : Party Γ → Γ.tw.W) (c : Challenge)
/-- The scores that a cheater can prove. A void rotation allows none. -/
def provable (j : Party Γ) : Set ℤ := if Γ.tw.void (ω j) then ∅ else allowed Γ.row c (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j)) (e j)
variable (C)
/-- Each cheater of the team can prove some score. -/
def Open : Prop := ∀ j ∈ A.1 ∩ C, (provable e ω c j).Nonempty
/-- `m⁺` and `m⁻`, the largest and the least total that the cheaters can prove. -/
def top : ℤ := ∑ j ∈ A.1 ∩ C, sSup (provable e ω c j)
def bottom : ℤ := ∑ j ∈ A.1 ∩ C, sInf (provable e ω c j)
/-- The distribution of the honest total, for uncut latents. -/
def honest : PMF ℤ := Scores.honestTotal ↥(A.1 \ C) (dev Γ.row)
/-- The lack, which is zero if some cheater can prove no score. -/
def lackAt (v : ℤ) : ℝ≥0∞ := if Open C A e ω c then Γ.row.lack (honest C A) (top C A e ω c) (bottom C A e ω c) v else 0
/-- The weights of the tilted draw. -/
def tilt (x : (Party Γ → Γ.tw.W) × ℤ) : ℝ≥0∞ :=
  unif (Party Γ → Γ.tw.W) x.1 * (Γ.row.upsilon (honest C A) x.2 + lackAt C A e x.1 c x.2)
end Test

/-! ## The strings -/
namespace Scores
/-- For entries and a challenge that are fixed before the strings, the lack has a mean mass of at most `Z - 1`. -/
def Lacks (Z : ℝ) : Prop := ∀ (A : Team Γ) e c, Fit c →
  mean (unif (Party Γ → Γ.tw.W)) (fun ω => ∑' v, lackAt C A e ω c v) ≤ .ofReal (Z - 1)
/-- With an independent honest total, the chance is at most `t` that each cheater can prove some score and `n_H + m⁺` or `n_H + m⁻` passes 7.3 nats in size. -/
def Tails (t : ℝ) : Prop := ∀ (A : Team Γ) e c, Fit c →
  mean (unif (Party Γ → Γ.tw.W)) (fun ω => mean (honest C A) fun n => ind (Open C A e ω c ∧
    ¬ ((|n + top C A e ω c| : ℤ) * delta ≤ 7.3 ∧ (|n + bottom C A e ω c| : ℤ) * delta ≤ 7.3))) ≤ .ofReal t
/-- The figures: `T'` signers at most, the factor `e_c (1 + 2⁻¹¹⁰) e_s` for each, and the moment `e^{0.51 α² ε²}` of a release. -/
def figures (r : Row) (Z α t : ℝ) : JointTest.Figures :=
  ⟨r.active, cutFactor * (1 + 2⁻¹ ^ 110) * smoothFactor (1 / 2 ^ 110), Z, α, Real.exp (0.51 * α ^ 2 * eps ^ 2), t, 1 / 2 ^ 110⟩
/-- All sets of strings are measurable. -/
instance (tw : Twists) : MeasurableSpace tw.W := ⊤
/-- The lemma on computed rotations, as a premise on the strings. A rotation that is not void has its integer matrix near its
exact rotation. Further, a uniform string has a joint distribution `p` with hidden reals `t` that give a rotation `rot t`. The reals
and the shift of the string have at most `k` times the distribution of an exact rotation (`Exact`) and an independent uniform shift, and
the rotation of the string is void or its integer matrix is near `rot t`, except with chance `x`. -/
structure Rotations (tw : Twists) (k x : ℝ) : Prop where
  own : ∀ w, ¬ tw.void w → Near near (tw.matrix w) (tw.turn w)
  behind : ∃ (T : Type) (_ : MeasurableSpace T) (τ : Measure T) (rot : T → Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (p : Measure (T × tw.W)),
    Exact T τ rot ∧ IsProbabilityMeasure p ∧ p.map Prod.snd = (unif tw.W).toMeasure ∧
    p.map (Prod.map id tw.shift) ≤ ENNReal.ofReal k • τ.prod shift.toMeasure ∧
    p {y | ¬ tw.void y.2 ∧ ¬ Near near (tw.matrix y.2) (rot y.1)} ≤ .ofReal x
/-- `Õ`, at 24 bits, by row and column. -/
def _root_.Pingo.Squares.Vectors.matrix (T : Squares.Vectors) (i j : Fin 257) : ℤ := (T.column j i + 2 ^ 15) / 2 ^ 16
/-- The program Twist: the shift from the low 32 bits of the first word, the rotation, its integer matrix and the test for a void
rotation. -/
def printed [Nonempty KeptWords] : Twists where
  W := Fin (2 ^ 64) × KeptWords
  finite := .ofFinite _
  shift w := (w.1.val % 2 ^ 32 : ℕ)
  turn w := (vectors w.2).turn
  matrix w := (vectors w.2).matrix
  void w := (vectors w.2).Void
/-- **The printed program meets the lemma on computed rotations**, at its figures. -/
def Printed : Prop := Nonempty KeptWords ∧ ∀ [Nonempty KeptWords], Rotations printed (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ))
end Scores
end Pingo
