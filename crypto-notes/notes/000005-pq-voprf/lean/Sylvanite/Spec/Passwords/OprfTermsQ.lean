import Sylvanite.Spec.Uc.QClaimsMixLite
import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Spec.Lemmas.Math.Passwords.InstRom
/-!
Helpers for the OPRF's terms in the quantum claims: the simulator `shown` for `u` keys, `spread`, the condition
`qfits` and the light count `qlight`.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk Quantum

variable {Leak : Type} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) (f : ℕ → Leak)
  {M : Reg Bytes} (hard : Stretch → Bytes → Bytes → Bytes)

/-- The simulator for `u` keys. -/
noncomputable abbrev shown (X : ℕ → Uc.QSim H Digest M ℕ) (u : ℕ) :=
  ((X (u - 1)).simulator encD (Classical.arbitrary _)).mapLeak f

/-- An error `η` and an amplitude `d` as a difference of probabilities. -/
noncomputable def spread (η d : ℝ≥0∞) : ℝ≥0∞ := η + 2 * (1 + rt η) * d + d ^ 2

/-- `t` covers all hash calls. The games finish each session at most once. -/
def qfits (n : Count) (g : ℕ × ℕ) (t : ℕ) : Prop := n.finish ≤ n.start ∧ qmixWork n g.1 g.2 + 2 ^ 43 ≤ t
/-- The light count, with a finish for each session. -/
def qlight (n : Count) (g : ℕ × ℕ) : ℕ := qmixLight { n with finish := n.start } g.1 g.2

end Sylvanite.Pw
