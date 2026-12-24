import Sylvanite.Spec.Uc.Claims
import Sylvanite.Spec.Uc.QMixAuth
import Sylvanite.Spec.Uc.QSim
import Sylvanite.Spec.Final.QClaimsPrf
/-!
Ingredients of the simulation claims for quantum environments: the hash calls that the bounds charge, with and without
compromises, an extraction error, and `NearBy`, which bounds the real world by the ideal world. The simulator depends
on the register and on the number of keys. Only queries are counted.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Quantum

/-- The hash calls that the bound charges, with `2 ^ w` for a request or a load. -/
def qucWork (w : ℕ) (n : Count) (g : ℕ) : ℕ :=
  n.hash + g + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ w * (n.eval + n.load) + 2 ^ 7 * (n.value + n.check) +
    2 ^ 41 * n.start + 2 ^ 14 * n.finish + 2 ^ 11

variable {Leak α : Type} {M : Reg Bytes} {free : Bytes → Prop}
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (k : Numbers) (w : ℕ)
  (X : ℕ → QSim (Bridge.RB Bytes Block) Digest M Leak)

/-! ### Clients that load any key -/

def Call.wCorrupt : Call free → ℕ | .corrupt _ => 1 | _ => 0

/-- The hash calls charged when there are also `m` compromises. -/
def qmixWork (n : Count) (g m : ℕ) : ℕ := qucWork 32 n (g + 2 ^ 30 * n.load + 2 ^ 38 * n.start +
  2 ^ 33 * n.finish + 2 ^ 12 * (n.value + n.check) + 2 ^ 11 * m)

noncomputable def qextract (T : ℕ) : ℝ≥0∞ := T / 2 ^ num(level / 2 - 8) + T * rt T / 2 ^ num(digestBits / 2 - 12)
/-- The real world is within an error `η` in the ideal world, a distance `d` in amplitude, and `ε`. -/
def NearBy (v : Bool) (lim : ℕ∞) (E : Env (Qrom M) free Leak α) (u : ℕ) (η d ε : ℝ≥0∞) : Prop :=
  ∀ P, Pr (real S lim E) P ≤
    (rt (Pr (ideal S ((X u).simulator encD (Classical.arbitrary _)) v lim E) P + η) + d) ^ 2 + ε

end Sylvanite.Final.Uc
