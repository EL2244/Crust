import Sylvanite.Spec.Math.Numbers.Rows
import Sylvanite.Proof.Math.Numbers.Bits
import Sylvanite.Proof.Math.Nizk.Client
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Proof.Math.Privacy.Concrete
/-! The table of bounds in params/bounds.md as text, and the odds of one nonce for a false claim. -/
open ENNReal
namespace Sylvanite.Numbers
open Privacy Sample Spec.Sample Math.Renyi Math.Projection Nizk

section
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Algebra (ZMod P.q) K]
  (cl : ClientCfg P K) (key : KeyCfg P) (c : Privacy.Consts)

/-- `2^g C(D, l) / C(d, l)` lies between `2^(lo/10)` and `2^(hi/10)`. Its inverse is the chance that `g` bits of grinding pass
and `l` uniform positions among `D` fall into a given set of `d`. -/
def Repair (D l d g lo hi : ℕ) : Prop :=
  2 ^ lo * d.choose l ^ 10 ≤ (2 ^ g * D.choose l) ^ 10 ∧
    (2 ^ g * D.choose l) ^ 10 ≤ 2 ^ hi * d.choose l ^ 10

end

/-! The table as text. -/

def tenths (t : ℕ) : String := "-" ++ toString (t / 10) ++ "." ++ toString (t % 10)
def pad (w n : ℕ) : String := String.ofList (List.replicate (w - (toString n).length) '0') ++ toString n
def slash (l : List String) : String := " / ".intercalate l

def rows : List (String × (Shown → String)) := [
  ("eps_prj, client / key", fun v => slash [tenths (10 * v.prj), tenths (10 * v.prj)]),
  ("client proof: degree / sumcheck / queries", fun v => slash ([v.clDeg, v.clSum, v.clQry].map tenths)),
  ("client proof error", fun v => tenths v.epsCl),
  ("key proof: degree / batching / queries", fun v => slash ([v.pkDeg, v.pkBatch, v.pkQry].map tenths)),
  ("eps_pk", fun v => tenths v.epsPk),
  ("eps_rank", fun v => tenths v.rank),
  ("leaf min-entropy, client / key (bits)", fun v => slash [toString v.entCl, toString v.entPk]),
  ("4 Dm eps1 / d_0 / d_1", fun v => slash ([v.smooth, v.d0, v.d1].map tenths)),
  ("eps_smp", fun v => tenths v.smp),
  ("eps_att / eps_ses over typed oracles, without eps_zk and T terms (b of the claims is simBits)",
    fun v => slash ["-" ++ toString v.leanAtt, "-" ++ toString v.leanSes]),
  ("p_max", fun v => v.pmax.elim "-" tenths),
  ("decryption margin: (CL Bd/L + Wd)/(q/2)", fun v => toString (v.ratio / 1000) ++ "." ++ pad 3 (v.ratio % 1000)),
  ("Renyi loss at 2^-" ++ toString num(level) ++ " (bits), order a",
    fun v => toString (v.loss / 100) ++ "." ++ pad 2 (v.loss % 100) ++ ", " ++ toString v.order)]

def Inputs.text (i : Inputs) : List String :=
  [toString i.aCl, toString i.aPk]

def render (cols : List Shown) : List (String × List String) := rows.map fun r => (r.1, cols.map r.2)

end Sylvanite.Numbers
