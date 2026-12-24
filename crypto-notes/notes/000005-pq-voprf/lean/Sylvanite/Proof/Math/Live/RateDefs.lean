import Sylvanite.Spec.Math.Live.RateDefs
import Sylvanite.Spec.Reductions
import Sylvanite.Proof.Math.Privacy.Defs
import Sylvanite.Spec.GamesObserve
/-! Success rates of the loops in KeyGen, Blind and the tag hash. -/
open ENNReal
namespace Sylvanite.Suite
variable (S : Suite)

/-- A KeyGen attempt succeeds with probability at least `a`, after any failed attempts that left
at most `T` entries. -/
def KeyRate (T : ℕ) (a : ℝ≥0∞) : Prop :=
  ∀ L, S.Leftover T L → a ≤ Pr (S.keyAttempt.run S.rom L) fun o => o.1.isSome = true

/-- A Blind attempt fails with probability at most `f`, under every key, for every admissible tag
value and nonzero points, and from every table of at most `T` entries. -/
def BlindFails (T : ℕ) (f : ℝ≥0∞) : Prop :=
  ∀ ck tag inputs h x, (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) → (∀ i, x i ≠ 0) →
    ∀ L : S.cl.L, L.length ≤ T →
    Pr ((S.blindAttempt ck tag inputs h x).run S.cl.ro L) (fun o => o.1 = none) ≤ f

/-- A fresh tag has no short lift with probability at most `ε`. -/
def TagFails (ε : ℝ≥0∞) : Prop := Pr (PMF.uniformOfFintype S.H.RT) (fun r => S.H.toH r = none) ≤ ε

end Sylvanite.Suite
