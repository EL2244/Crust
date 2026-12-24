import Common.Hardness
import Common.Ladder.Statement.Convolve
/-! # Rows, and the deferral of nonces

A signing session adds the nonces of its honest signers, and each signer but the last shows the image of its nonce before
the challenge exists. The *pool* is this situation on vectors alone. Deferral says that each early image may be replaced
by a uniform vector, with the nonce drawn later inside the sum. The cost is one MLWE sample (`Deferral`), or a statistical
distance if the nonces are wide enough (`Smoothed`, `Wide`), beside a factor for rounding. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Ladder
export Common (image box)

/-- A row of parameters for keys of a given number of makers: the bits `b` of a nonce's commitment, the budget `B`, the radius
`R` of steering, the widths of a nonce, and the distribution that the sampler gives a nonce. -/
structure Row where (b B : ℕ) (R : ℤ) (σ1 σ2 : ℝ) (nonce : PMF Pair)
/-- The exact Gaussian that stands for a sum of `k` nonces of the row. -/
def Row.wide (ρ : Row) (k : ℕ) : PMF Pair := gauss₂ (ρ.σ1 * √k) (ρ.σ2 * √k)
/-- A program that calls `H` and a game with the calls `Q`. -/
abbrev Beside {Q : Type} (R : Q → Type) := Prog (Bytes ⊕ Q) (Two (fun _ => Out) R)
/-- Runs it against a game that draws from distributions and keeps a state. -/
def beside {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Beside R α) (s : σ) : P α :=
  Prod.fst <$> p.serve (fun | .inl y, s => (·, s) <$> call y | .inr x, s => sample (h x s)) s
def scale₂ (c : Fin 256 → ℤ) (s : Pair) : Pair := (scale c s.1, scale c s.2)

namespace Pool
variable {I : Type} (row : I → Row)
/-- `early` adds a nonce to the session `i` and shows its image. `last` adds one more and gives the sum. -/
inductive Call (I : Type) | early (i : I) | last (i : I)
abbrev Call.Reply : Call I → Type | early _ => Vec 6 Fq | last _ => Pair
abbrev Player (I : Type) := Mat → Beside (Call.Reply (I := I)) Prop
/-- The count of early calls, and for each session the nonces put off, the sum of those drawn and a sum drawn ahead. -/
structure State (I : Type) where (turn : ℕ) (off : I → ℕ) (sum : I → Pair) (ahead : I → Option Pair)
def State.empty : State I := ⟨0, fun _ => 0, 0, fun _ => none⟩
/-- The early calls before turn `ν` show a uniform vector, and their nonces are put off to the call `last`. -/
def world (ν : ℕ) (A : Mat) : (x : Call I) → State I → PMF (x.Reply × State I)
  | .early i, s => if s.turn < ν then
      (·, { s with turn := s.turn + 1, off := update s.off i (s.off i + 1) }) <$> unif _
    else (fun x => (image A x, { s with turn := s.turn + 1, sum := update s.sum i (s.sum i + x) })) <$> (row i).wide 1
  | .last i, s => (fun r => (r + s.sum i,
      { s with off := update s.off i 0, sum := update s.sum i 0, ahead := update s.ahead i none })) <$>
      (s.ahead i).elim ((row i).wide (s.off i + 1)) pure
def chance (ν : ℕ) (D : Player I) : ℝ := Pr do let A ← sample (unif Mat); beside (world row ν A) (D A) .empty
/-- The part of a nonce that depends on the sum `r` of `g + 1` nonces, of which it is one, less a part of width `a`. -/
def rest {n : ℕ} (σ a : ℝ) (g : ℕ) (r : Vec n ℤ) : PMF (Vec n ℤ) :=
  each _ fun k => gauss √(σ ^ 2 * g / (g + 1) - a ^ 2) (r k / (g + 1))
/-- At turn `ν` the solver draws ahead the sum of this nonce, those put off and the last one, and shows `b` plus the image of the rest. -/
def solver (a1 a2 : ℝ) (D : Player I) (ν : ℕ) (A : Mat) (b : Vec 6 Fq) : P Prop := beside (fun
  | .early i, s => if s.turn = ν then do
      let g := s.off i + 1; let r ← (row i).wide (g + 1)
      let v := (← rest (row i).σ1 a1 g r.1, ← rest (row i).σ2 a2 g r.2)
      pure (b + image A v, { s with turn := s.turn + 1, ahead := update s.ahead i (some r) })
    else world row ν A (.early i) s
  | x, s => world row ν A x s) (D A) State.empty
/-- **The reduction for turn `ν`.** It widens a stock MLWE sample to a Gaussian of width 64 and runs the solver on it. -/
def toMlwe (D : Player I) (ν : ℕ) : World.rom.Distinguisher (Vec 6 Fq) :=
  widenM (W := .rom) (restAt 64 64 0) fun a => solver row 64 64 D ν a.2
/-- **Deferral.** Putting off the first `V` early nonces costs one term of ML-DSA-65's MLWE for each, and a factor for
rounding. -/
def Deferral : Prop := ∀ (I : Type) (row : I → Row), (∀ i, 128 ≤ (row i).σ1 ∧ 128 ≤ (row i).σ2) → ∀ (D : Player I) (V : ℕ),
  chance row 0 D ≤ Real.exp (V / 2 ^ 97) * (chance row V D + ∑ ν ∈ range V, |World.rom.mlwe65 (toMlwe row D ν)|)
/-- The image of a Gaussian pair of widths `s₁`, `s₂` lies within `η` of uniform, as a mean over the matrix. -/
def Evens (η s1 s2 : ℝ) : Prop :=
  mean (unif Mat) (fun A => .ofReal (statDist (image A <$> gauss₂ s1 s2) (unif _))) ≤ .ofReal η
/-- **Statistical deferral.** Given the sum of its session, a nonce of width `σ` holds an independent part of width `s` if
`2 s² + 18 ≤ σ²`. So each early nonce costs the distance `η` of that part's image from uniform, and a factor for rounding, if `3 ≤ s`. -/
def Smoothed : Prop := ∀ (I : Type) (row : I → Row) (η s1 s2 : ℝ), 0 ≤ η → Evens η s1 s2 → 3 ≤ s1 → 3 ≤ s2 →
  (∀ i, (0 < (row i).σ1 ∧ 2 * s1 ^ 2 + 18 ≤ (row i).σ1 ^ 2) ∧ 0 < (row i).σ2 ∧ 2 * s2 ^ 2 + 18 ≤ (row i).σ2 ^ 2) →
  ∀ (D : Player I) (V : ℕ), chance row 0 D ≤ Real.exp (V / 2 ^ 97) * (chance row V D + V * η)
/-- Widths that serve nonces from `9695` and `1045.2` on. -/
def Wide : Prop := Evens (1 / 2 ^ 220) 6855 739
end Pool
end Flurry
