import Graupel.Statement.RejectionFit
import Graupel.Witness.Tamper.CorrectSpec
/-! # Graupel after a tampered key generation: a control on a long value added to the row of Γ

The control adds to the row of Γ the payload of a move by -2 ^ 34 at the first entry, about 0.27 L. This value is really
added, so the honest parties run on the changed table. The test on errors refuses the change, whatever moves it names.
With the test cut the change would count. The table is then a true table for the moved Γ, some evaluator inside the premise
follows it, and the rejection test at this Γ misses the conditions of the rejection theorem for all public distributions
and rates. At each allowed move of Γ it meets them.

So the test, with some bound on the move of Γ, protects a condition of the proof. The condition that the proof finds missed
is the fixed cap 0.5675 on the rate. The miss holds whatever shift of a response the tests name, and at the key 0 too,
whose shift is 0 (AnyShift). No claim shows that a condition which reads the shift fails as well, a forgery or a leak of
the key, or that the figures 42,200 and 11,900 are tight. The evaluator is no program, and no claim says that the circuit
follows this move, since its bounds on noise are proved for short Γ alone. No control covers long values on other rows or
the bound on the seed values. -/
noncomputable section
namespace Graupel.Tamper.Long
open Classical Finset Common Graupel.Rejection.Abstract Graupel.Rejection.Fit

/-- The long move of Γ. -/
def far : Gamma := Pi.single 0 (-2 ^ 34)
/-- The keys with the payload of this move added to the table, and with the moved Γ. -/
def pushed (κ : Keys) : Keys :=
  { κ with table := { κ.table with bodiesSk := κ.table.bodiesSk + payloadSk 0 0 far }, Γ := κ.Γ + far }
/-- For some public distributions P₀ of v and rates g, the true chances of the test on the challenge c meet the conditions
of the rejection theorem. -/
def FairAt (s : Pair) (Γ : Gamma) (c : Challenge) : Prop := ∃ P₀ g : Fin 7 → Fin P4 → ℝ, Fair (Y := layout) (V := Unit) blockSource
  { v k _ := placed k (Rejection.challengeTimes c s)
    supp _ _ _ h := sum_eq_zero fun j e => absurd (mem_filter.2 ⟨mem_univ _, j, (mem_filter.1 e).2⟩) h
    P0 k _ := P₀ k
    g k _ := g k
    pa k _ v ξ := chanceGiven ξ (Rejection.Fit.verdict s Γ k c · = (v, true))
    pr k _ v ξ := chanceGiven ξ (Rejection.Fit.verdict s Γ k c · = (v, false)) }

/-- The added value is 0 on each row but that of Γ. -/
def RowAlone : Prop := ∀ i : Fin rowsUnderSk.length, rowsUnderSk[i].kind ≠ .gamma → payloadSk 0 0 far i = 0
/-- On keys that pass, each change that adds this value fails the test. -/
def Refused : Prop := ∀ κ (d : Change), Short κ → d.sk = payloadSk 0 0 far → ¬ Short (d.moved κ)
/-- Measured from the moved Γ, the errors of the changed table are those of the dealer. -/
def Holds : Prop := ∀ κ, Short κ → Short (pushed κ)
/-- Some evaluator inside the premise passes all blocks and is right for the changed table with the moved Γ. -/
def Followed : Prop := ∃ E : Evaluator, (∀ b, E.passes b) ∧ E.Alike ∧ Correct E (2 ^ (-990 : ℝ)) ∧
  keyGenDist.toOuterMeasure {κ | ¬ E.Right (pushed κ)} ≤ .ofReal (2 ^ (-990 : ℝ))
/-- For each key and Γ of the dealer and each good challenge, the test is fair after each allowed move, and it is not fair
after the long one. In the proof it accepts the nonce 0 with chance 0.57 or more, where the conditions allow 0.568. -/
def Unfair : Prop := ∀ s ∈ testedKey.support, ∀ Γ ∈ (roundedGamma (gammaCentre s)).support, ∀ c, GoodChallenge c →
  (∀ g : Near, FairAt s (Γ + g.1) c) ∧ ¬ FairAt s (Γ + far) c
/-- After the long move, tests with the true chances to accept are not fair, whatever shift they name. The dealer can draw
the key 0, whose shift is 0. -/
def AnyShift : Prop := (∀ s ∈ testedKey.support, ∀ Γ ∈ (roundedGamma (gammaCentre s)).support, ∀ c, GoodChallenge c →
    ∀ A : Tests layout Unit (Fin P4) _, (∀ k v ξ, A.pa k () v ξ = chanceGiven ξ (Rejection.Fit.verdict s (Γ + far) k c · = (v, true))) →
    ¬ Fair blockSource A) ∧ 0 ∈ testedKey.support ∧ ∀ k c, placed k (Rejection.challengeTimes c 0) = 0
def Claims : Prop := RowAlone ∧ Refused ∧ Holds ∧ Followed ∧ Unfair ∧ AnyShift
end Graupel.Tamper.Long
