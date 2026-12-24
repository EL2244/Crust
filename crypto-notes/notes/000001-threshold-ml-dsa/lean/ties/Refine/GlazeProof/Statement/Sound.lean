import Refine.GlazeProof.Statement.Verifier
import Glaze.Statement.CombTable
import Glaze.Statement.Verifiers
/-! # What the relation gives, and the algebra of the IOP

A matrix over F that meets the constraints holds integers, with no wrap modulo P up to the cut of the inner product. The
equation of the score stays in F. They put the sent score in the form that
Glaze.CheatersTotal and ProvedTotal take as a premise. All integers below but the radius and the rests are functions
of the statement and of the rows that a party commits before the toss. -/
noncomputable section
namespace Refine.Glaze.Argument
open Finset Real

variable (s : Input) (w : Place → F)
/-- The committed direction a, from its digits. -/
def dirOf (t : ℕ) : ℤ := ∑ k ∈ range 4, 9 ^ k * (w (aDigit k t)).valMinAbs
/-- The committed kappa. -/
def kappaOf (m : ℕ) : ℤ := (Reading.kappa ⟨1, w⟩ m).valMinAbs
/-- kappa c in Z[X]/(X^256 + 1). -/
def productOf (t : ℕ) : ℤ := ∑ m ∈ range 256, turned s.challenge m t * kappaOf w m
/-- k = (kappa c, varsigma), where varsigma is the integer root of b^2 less the squared length of kappa c. -/
def padded (t : ℕ) : ℤ :=
  if t < 256 then productOf s w t else Nat.sqrt (s.b ^ 2 - ∑ i ∈ range 256, productOf s w i ^ 2).toNat
/-- The rounded rotation times a vector. -/
def rotate (a : ℕ → ℤ) (t : ℕ) : ℤ := ∑ i ∈ range 257, s.rotation.getD (257 * t + i) 0 * a i
/-- The inner product of k and f = O a. -/
def inner : ℤ := ∑ t ∈ range 257, padded s w t * rotate s (dirOf w) t
/-- The shell that the committed indices name after the shifts of the toss. -/
def shellOf : ℕ :=
  let t := ((w (tail 0)).val + s.shifts.getD 0 0) % 32
  if t < 31 then t else 31 + ((w (tail 1)).val + s.shifts.getD 1 0) % 32

/-- The premise on the statement: the rotation stretches no vector by more than 1.02 * 2^14, and the ends of the shells are
words of 32 bits. -/
def Bounded : Prop :=
  (∀ a : ℕ → ℤ, 10 ^ 4 * ∑ t ∈ range 257, rotate s a t ^ 2 ≤ 102 ^ 2 * 2 ^ 28 * ∑ i ∈ range 257, a i ^ 2) ∧
  ∀ x ∈ s.low ++ s.high, x < 2 ^ 32

/-- **The relation in integers.** The indices are below 32, a and kappa lie in their ranges, k is no longer than b,
and the radius lies in the named shell. The sent score less the share of E is -half_b2 - m0 rho n1 within the slack, modulo P, where
n1 is the inner product over 9^6, rounded. The links are true. -/
def Integers : Prop := ∀ s w, WellFormed s → Bounded s → Meets s w →
  (w (tail 0)).val < 32 ∧ (w (tail 1)).val < 32 ∧ (∀ t < 257, |dirOf w t| ≤ half 4) ∧ ∑ t ∈ range 257, dirOf w t ^ 2 ≤ 4101 ^ 2 ∧
  |kappaOf w 0| ≤ half 5 ∧ (∀ m < 256, m ≠ 0 → |kappaOf w m| ≤ half 3) ∧ ∑ t ∈ range 257, padded s w t ^ 2 ≤ s.b ^ 2 ∧
  ∑ t ∈ range 256, productOf s w t ^ 2 ≤ s.b ^ 2 ∧
  (∃ ρ n1 n0 rest : ℤ, s.low.getD (shellOf s w) 0 ≤ ρ ∧ ρ ≤ s.high.getD (shellOf s w) 0 ∧ inner s w = 9 ^ 6 * n1 + n0 ∧
    |n1| ≤ half 8 ∧ |n0| ≤ half 6 ∧ |rest| ≤ slack ∧ s.sent - w (tail 2) = -s.halfB2 - (s.m0 * ρ * n1 : ℤ) + rest) ∧
  ∀ j < 4, s.links.getD j 0 = w (tail (3 + j)) + s.lambda.getD j 0 * w (tail 2)

/-- The scores θ that the relation allows to a party whose rows from before the toss, those below 102, are C: some later rows
complete C to a witness for the sent value θ + E. -/
def Allows (C : Place → F) (θ : F) : Prop :=
  ∃ w : Place → F, (∀ p : Place, p.1 < 102 → w p = C p) ∧ Meets { s with sent := θ + C (tail 2) } w
/-- The tolerance, for the scale S of kappa, a bound top on the ends of the shells, and the integer h for B^2/2. -/
def tolerance (S B : ℝ) (top : ℕ) (h : ℤ) : ℝ :=
  Glaze.unit * slack + top / 2 ^ 10 * half 6 / (2 ^ 26 * S) + |B ^ 2 / 2 - Glaze.unit * h|

/-- β = |a| / 2^12. -/
def lengthOf (C : Place → F) : ℝ := √(∑ t ∈ range 257, (dirOf C t : ℝ) ^ 2) / 2 ^ 12
/-- ξ is minus the inner product of k / S with the image of the unit vector a / |a| under the rounded rotation over 2^14. -/
def cosineOf (S : ℝ) (C : Place → F) : ℝ := -(inner s C : ℝ) / (S * 2 ^ 26 * lengthOf C)
/-- The ends of the named shell. -/
def lowOf (C : Place → F) : ℝ := s.low.getD (shellOf s C) 0 / 2 ^ 10
def highOf (C : Place → F) : ℝ := s.high.getD (shellOf s C) 0 / 2 ^ 10
/-- The statement is well formed and bounded, half_b2 is the integer h, S m0 ln 2 = 6 * 9^6, B is b / S, and no shell ends above
top. -/
def AtRow (S B : ℝ) (top : ℕ) (h : ℤ) : Prop :=
  WellFormed s ∧ Bounded s ∧ s.halfB2 = h ∧ S * s.m0 * log 2 = 6 * 9 ^ 6 ∧ B = s.b / S ∧ ∀ x ∈ s.high, x ≤ top

/-- **The relation of the forced radius**, as Glaze.ProvedTotal takes it for one cheater. The values β, ξ and the ends
of the shell read the rows C, the toss and the challenge alone. Each score that the relation allows is an integer z in the
unit u of scores, with |u z + B^2/2 - β ρ ξ| within the tolerance for a radius ρ in the shell. Here ξ reads the rounded
rotation and the integer root varsigma, where the model has an exact rotation and a vector of length B. The score fixes z modulo P only,
about 27.7 nat, so the claim has content where the interval for z is shorter. -/
def Forced : Prop := ∀ s C (S B : ℝ) (top : ℕ) (h : ℤ), AtRow s S B top h →
  0 ≤ lengthOf C ∧ 0 ≤ lowOf s C ∧ ∀ θ, Allows s C θ → lengthOf C ≤ 4101 / 4096 ∧ |cosineOf s S C| ≤ 1.02 * B ∧
    ∃ (z : ℤ) (ρ : ℝ), θ = z ∧ lowOf s C ≤ ρ ∧ ρ ≤ highOf s C ∧
      |Glaze.unit * z + B ^ 2 / 2 - lengthOf C * ρ * cosineOf s S C| ≤ tolerance S B top h
/-- **The cheaters' total.** Take a scene of the model in which the total at member i is true, and in which the scores open
to each cheater j are among those that its statement and its rows allow. Then the listed scores sum to E, the honest scores
and an integer a, with u a between the least and the largest total that the named shells leave. -/
def Total : Prop := ∀ (n : ℕ) [NeZero n] (Pool Content K Label : Type) (x : Glaze.Scene n F Pool Content K Label)
  (i : ZMod n) (s : ZMod n → Input) (C : ZMod n → Place → F) (S B : ℝ) (top : ℕ) (h : ℤ), x.TotalAt i →
  (∀ j ∈ x.cheaters, AtRow (s j) S B top h ∧
    ∀ θ, x.relation (x.view i).pool (x.view i).content (x.view i).attempt j θ → Allows (s j) (C j) θ) →
  let part := fun j ξ => lengthOf (C j) * Glaze.excess (lowOf (s j) (C j)) (highOf (s j) (C j)) ξ
  ∃ a : ℤ, x.total i = (x.entriesAt i).coin + ∑ j ∈ x.cheatersᶜ, x.score j + a ∧
    ∑ j ∈ x.cheaters, (-B ^ 2 / 2 - tolerance S B top h - part j (-cosineOf (s j) S (C j))) ≤ Glaze.unit * a ∧
    Glaze.unit * a ≤ ∑ j ∈ x.cheaters, (-B ^ 2 / 2 + tolerance S B top h + part j (cosineOf (s j) S (C j)))
/-- **The tolerance is small**: under 0.0037 nat for a scale of at least 4,000, radii up to 32, and h within 10^-6 nat of
B^2/2. -/
def Tight : Prop := ∀ (S B : ℝ) (top : ℕ) (h : ℤ), 4000 ≤ S → top ≤ 2 ^ 15 →
  |B ^ 2 / 2 - Glaze.unit * h| ≤ 1 / 10 ^ 6 → tolerance S B top h ≤ 37 / 10 ^ 4
/-- The constraints of score and link, read again in the form of Glaze.Scene.Sound. -/
def Paired : Prop := ∀ s w, Meets s w → ∃ θ, Allows s w θ ∧ s.sent = w (tail 2) + θ ∧
  ∀ j < 4, s.links.getD j 0 = w (tail (3 + j)) + s.lambda.getD j 0 * w (tail 2)

/-- **The offsets.** The verifier adds the opened leaf to the rows below 69 and the later entries to the rows from 102 on,
each value at its own place, and nothing elsewhere. -/
def Placed : Prop := ∀ opened later : List F, opened.length = 1035 → later.length = 671 →
  (∀ x ∈ leafPlaces.zip opened ++ laterPlaces.zip later, offsets opened later x.1 = x.2) ∧
  (∀ p, p ∉ leafPlaces ++ laterPlaces → offsets opened later p = 0) ∧
  (∀ p ∈ leafPlaces, p.1 < 69) ∧ ∀ p ∈ laterPlaces, 102 ≤ p.1
/-- The step from an accepted proof to a witness, for one proof: some witness agrees with C plus the opened leaf on the rows from
before the toss. It has content only for rows C that are fixed before the proof, as those behind the block's commitment.
No claim here fixes them. -/
def Extracts (H : Hash) (L : Level) (C : Place → F) (B : Common.Bytes) : Prop :=
  accepts H L s B = some true → ∃ w, Meets s w ∧ ∀ p : Place, p.1 < 102 → w p = C p + offsets s.opened [] p

/-- The combinations of the constraints under the challenges γ: that of the parallel ones is zero in each column, and that
of the global ones misses its target by μ. -/
def Combined (γ : List F) (μ : F) : Prop :=
  (∀ c < 16, combine γ (parallels.map (· fun r => w (r, c))) = 0) ∧
  combine (γ.drop 103) ((globals s).map fun g => g.target - g.form ⟨1, w⟩) = μ
/-- **The two relations on the columns.** If they hold at the points 1 to 16, as they do if they hold as identities of
polynomials, with the entries of w as the values of the rows, then the combinations hold, with μ the sum of the mask of Q2
over these points. -/
def OnColumns : Prop := ∀ s w (γ q1 q2 : List F) (m1 m2 : ℕ → F),
  (∀ c < 16, Relations s γ q1 q2 (c + 1 : ℕ) (fun r => w (r, c)) (m1 c) (m2 c)) → Combined s w γ (∑ c ∈ range 16, m2 c)
/-- **Few challenges hide a false witness.** If w misses a constraint, then for each μ at most one in P of all lists of 762
challenges makes the combinations hold. -/
def FewChallenges : Prop := ∀ s w (μ : F), ¬ Meets s w →
  Nat.card {γ : Fin 762 → F // Combined s w (List.ofFn γ) μ} ≤ Moulin.P ^ 761
/-- The same for n repetitions: at most one in P^n. -/
def FewRows : Prop := ∀ s w (n : ℕ) (μ : Fin n → F), ¬ Meets s w →
  Nat.card {γ : Fin n → Fin 762 → F // ∀ k, Combined s w (List.ofFn (γ k)) (μ k)} ≤ Moulin.P ^ (761 * n)

end Refine.Glaze.Argument
