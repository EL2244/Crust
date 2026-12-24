import Common.Ladder.Statement.Convolve
import Common.Ladder.Statement.Forgery
import Common.Seeded
/-! # Further steps: key recovery, ExpandA as an oracle, and the forms with one oracle -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal

/-- A program that gets `t` and outputs a candidate for the key. -/
abbrev Finder (W : World) := Rho × Mat → Vec 6 Fq → W.Prog Pair
/-- Runs the finder, and accepts if it outputs a preimage of `t` with coefficients of size at most `b`. -/
def finds {W : World} (b : ℕ) (B : Finder W) : W.Distinguisher (Vec 6 Fq) := fun a t => do
  let s ← B a t
  pure (size s.1 ≤ b ∧ size s.2 ≤ b ∧ image a.2 s = t)
/-- **Key recovery** solves MLWE, since few vectors have a short preimage. At `b = 4` the last term is under `2^-26000`, and it
passes 1 near `b = 3000`. -/
def KeyRecovery : Prop := (∀ (W : World) (χ : PMF Pair) (b : ℕ) (B : Finder W),
    onReal W χ (finds b B) ≤ W.mlwe χ (finds b B) + (2 * b + 1) ^ 2816 / q ^ 1536) ∧
  ((2 * 4 + 1) ^ 2816 / q ^ 1536 : ℝ) ≤ 1 / 2 ^ 26000

/-! ## ExpandA as a random oracle -/
section Expand
open Seeded
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- Answers ExpandA at `ρ` by `A`, and passes all other calls on. -/
def embed {α : Type} (a : Rho × Mat) (p : (World.romWith (withExpand ν)).Prog α) : (World.romWith (withExpand ν)).Prog α :=
  p.via fun
    | .inr (.inl rho) => if rho = a.1 then pure a.2 else call (R := Two (fun _ => Out) (Two (fun _ => Mat) V)) (.inr (.inl rho))
    | x => call x
/-- **Embedding the matrix.** A game that draws the matrix first has one distribution, whether `A` is read from the oracle
or drawn apart and written into it. So the problems on a uniform matrix cover ExpandA as a random oracle, with no loss. The
answer at each point is a function of `a` and of one call. -/
def EmbedMatrix : Prop := ∀ (Z α : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z))
  (f : Rho × Mat → (World.romWith (withExpand ν)).Prog α),
  (oracles ν).world.env.law ((oracles ν).world.matrix >>= f) =
    (World.romWith (withExpand ν)).env.law do let a ← (World.romWith (withExpand ν)).matrix; embed ν a (f a)
/-- **Embedding many matrices.** The same for `G` uniform seeds of honest parties, up to the probability that two of
them are equal. -/
def EmbedMany : Prop := ∀ (Z α : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (G : ℕ)
  (f : (Fin G → Rho × Mat) → (World.romWith (withExpand ν)).Prog α), let W := World.romWith (withExpand ν)
  statDist (W.env.law ((each G fun _ => (oracles ν).world.matrix) >>= f))
    (W.env.law do let a ← each G fun _ => W.matrix; (List.ofFn a).foldr (embed ν) (f a)) ≤ G ^ 2 / 2 ^ 257
end Expand

/-- **Looser bounds make the search problems no harder.** So a solution of `msis65` is one at the published bound, and a
forgery within 55 hints is one for the verifier with no limit on hints. -/
def Bounds : Prop := ∀ W : World,
  (∀ b₁ b₂ b₁' b₂' : ℕ, b₁ ≤ b₁' → b₂ ≤ b₂' →
    (∀ B, W.msis b₁ b₂ B ≤ W.msis b₁' b₂' B) ∧ ∀ B, W.stmsis b₁ b₂ B ≤ W.stmsis b₁' b₂' B) ∧
  (∀ B, W.msis65 B ≤ W.msisPublished B) ∧
  ∀ full χ (ω ω' : ℕ) (B : KeyOnly W), ω ≤ ω' → W.nma full χ ω B ≤ W.nma full χ ω' B

/-- The forms with the hash as the only oracle are cases of the problems in `World.rom`. -/
def OlderForms : Prop := (∀ p : P Prop, Pr p = World.rom.Pr p) ∧
  (∀ (χ : PMF Pair) (D : Mat → Vec 6 Fq → P Prop),
    gap (fun A => image A <$> χ) (fun _ => unif _) D = |World.rom.mlwe χ fun a => D a.2|) ∧
  (∀ (w1 w2 : ℕ) (A : Mat), (do pure (A.app (← box 5 w1) + (← box 6 w2))) =
    image A <$> indep₂ (fun _ => interval (-w1) (2 * w1)) fun _ => interval (-w2) (2 * w2)) ∧
  (∀ s1 s2, gauss₂ s1 s2 = gaussAt s1 s2 0) ∧
  ∀ (N : ℕ) π1 π2 σ1 σ2 (D : Mat → Vec 6 Fq × (Fin N → Hint) → P Prop),
    gap (hinted N π1 π2 σ1 σ2 True) (hinted N π1 π2 σ1 σ2 False) D =
      |World.rom.hintMlwe N (gauss₂ π1 π2) (gauss₂ σ1 σ2) fun a => D a.2|
end Common.Ladder
