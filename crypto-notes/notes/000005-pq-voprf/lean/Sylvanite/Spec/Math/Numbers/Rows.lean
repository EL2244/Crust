import Sylvanite.Spec.Games
import Sylvanite.Spec.Math.Numbers.Bits
import Sylvanite.Spec.Math.Nizk.Key
import Sylvanite.Spec.Math.Privacy.Concrete
import Meta.Num
/-! The rows of the table of bounds in params/bounds.md: what each entry claims. Witness/RowTerms.lean ties the rows for
views, selection, rounds of the proofs, rank and the norm of keys to the theorems in which these terms occur. -/
open ENNReal
namespace Sylvanite.Numbers
open Privacy Sample Spec.Sample Math.Renyi Math.Projection Nizk

/-- One column of the table. Logarithms are in tenths of a bit, negated. -/
structure Shown where
  /-- Level of the three projections, in bits. -/
  prj : ℕ
  (clDeg clSum clQry epsCl pkDeg pkBatch pkQry epsPk rank : ℕ)
  /-- Leaf entropy in bits. -/
  (entCl entPk : ℕ)
  (smooth d0 d1 smp : ℕ)
  /-- Bits of privacy of one attempt (`Suite.ViewHides` with `Suite.ShortWhp`) and of one session (`Simulated`). -/
  (leanAtt leanSes : ℕ)
  pmax : Option ℕ
  /-- Thousandths. -/
  ratio : ℕ
  /-- Hundredths of a bit, and the order. -/
  (loss order : ℕ)

/-- What the entries depend on besides the suite: the analysis thresholds. -/
structure Inputs where
  (aCl aPk : ℕ)

section
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Algebra (ZMod P.q) K]
  (cl : ClientCfg P K) (key : KeyCfg P) (c : Privacy.Consts)

/-- `Dm`. -/
def dim (P : Params) : ℕ := P.G * ((P.e + 1) * P.m * P.N)

/-- The left side of the width condition for the privacy of one attempt; `es` is its inverse square root. -/
noncomputable def budget : ℝ :=
  1 / (width C.ladβ / 2 ^ C.κβ) ^ 2 + c.a1 / width C.ladR ^ 2 + (c.σv + c.σk) ^ 2 / width C.ladW ^ 2
    + c.u1 ^ 2 / width C.ladY0 ^ 2 + c.u2 ^ 2 / width C.ladY1 ^ 2

noncomputable def smooth : ℝ≥0∞ := ENNReal.ofReal (4 * dim P * eps1 (√(budget C c))⁻¹)
noncomputable def d0 : ℝ≥0∞ := ENNReal.ofReal (binTail c.J c.k1 c.FM c.s2 (c.u1 ^ 2 : ℕ))
noncomputable def d1 (P : Params) : ℝ≥0∞ := ENNReal.ofReal
  (binTail c.J' c.k2 (P.G * P.N * (c.v + c.u) ^ 2 : ℕ) ((c.σv + c.σk) ^ 2 : ℕ) (c.u2 ^ 2 : ℕ))

/-- The error of one Gauss call (`gauss_close`). -/
noncomputable def callErr (l : Ladder) (n : ℕ) : ℝ≥0∞ :=
  (n * (l.length + 1) : ℕ) / 2 ^ 116 + overflow (n * (l.length + 1) + 1)

/-- `eps_smp`: the calls of one Blind attempt, and the rounding of each coset coordinate. -/
noncomputable def epsSmp : ℝ≥0∞ :=
  P.G * (callErr C.ladW (P.m * P.N) + (P.e + 1 : ℕ) * callErr C.ladβ (P.m * P.N)
    + 2 * callErr C.ladR (P.n * P.N)) + callErr C.ladY0 C.J0 + callErr C.ladY1 C.J1
    + dim P * ENNReal.ofReal (cosetErr C.κβ (width C.ladβ) (1 / 2 ^ 128))

noncomputable def epsSum : ℝ≥0∞ := 2 / (P.q ^ cl.e : ℕ)
noncomputable def epsRank : ℝ≥0∞ := (2 * cl.μ - 2 : ℕ) / (P.q ^ cl.e : ℕ)
noncomputable def epsBatch : ℝ≥0∞ := ((P.q ^ key.ρ : ℕ) : ℝ≥0∞)⁻¹

/-- `p_max` of the bound on verifiability. -/
noncomputable def pMax : ℝ≥0∞ :=
  if C.reps = 0 then ((2 ^ P.nChk : ℕ) : ℝ≥0∞)⁻¹
  else (1 + P.nChk / 2 ^ 64) ^ P.nChk / P.nChk.choose C.reps

/-- `F_tot²`. -/
def fTot : ℕ := c.F0 + c.F1 + c.F2

/-- The claims of one column, for all entries but `leanAtt` and `leanSes`. -/
structure Holds (i : Inputs) (v : Shown) : Prop where
  /-- `c` holds the constants of the privacy of one attempt for this suite. -/
  fits : c.Fits P ∧ Matches C c
  thr : cl.k + cl.l ≤ i.aCl ∧ key.dq ≤ i.aPk
  prj : Sound cl.J₀ v.prj P.q (P.B ^ 2) cl.T₀ ∧ Sound cl.J₁ v.prj P.q (P.W ^ 2) cl.T₁ ∧
    Sound key.J v.prj P.q key.C.B2.toNat key.T2
  clDeg : Le2 (epsDeg (2 ^ cl.logN) (cl.k + cl.l) i.aCl P.q cl.η) v.clDeg
  clSum : Le2 (epsSum cl) v.clSum
  clQry : Le2 (epsQuery (2 ^ cl.logN) cl.l i.aCl cl.g) v.clQry
  epsCl : v.epsCl ≤ v.clDeg ∧ v.epsCl ≤ v.clSum ∧ v.epsCl ≤ v.clQry ∧ v.epsCl ≤ 10 * v.prj
  pkDeg : Le2 (epsDeg (2 ^ key.logD) (key.k + key.l) i.aPk P.q key.η) v.pkDeg
  pkBatch : Le2 (epsBatch key) v.pkBatch
  pkQry : Le2 (epsQuery (2 ^ key.logD) key.l i.aPk key.g) v.pkQry
  epsPk : v.epsPk ≤ v.pkDeg ∧ v.epsPk ≤ v.pkBatch ∧ v.epsPk ≤ v.pkQry ∧ v.epsPk ≤ 10 * v.prj
  rank : Le2 (epsRank cl) v.rank
  ent : 2 ^ v.entCl ≤ P.q ^ cl.nr ∧ 2 ^ v.entPk ≤ P.q ^ key.nr
  smooth : Le2 (smooth C c) v.smooth
  d0 : Le2 (d0 c) v.d0
  d1 : Le2 (d1 c P) v.d1
  smp : Le2 (epsSmp C) v.smp
  pmax : (v.pmax = none ↔ P.nChk = 0) ∧ ∀ t ∈ v.pmax, Le2 (pMax C) t
  ratio : 1000 * (2 * (P.CL * P.B + P.L * P.W)) ≤ v.ratio * (P.L * P.q)
  loss : Real.pi * v.order * (v.order - 1) / width C.ladG ^ 2 * (fTot c : ℚ) < 1 ∧
    maskMoment C.Jg v.order (width C.ladG) (fTot c : ℚ) * 2 ^ num(level)
      ≤ (2 ^ ((v.loss : ℝ) / 100)) ^ v.order

end

/-- What the entry `b` for sessions claims. Over typed random oracles, an environment that makes `qH` hash calls, starts `qS`
sessions under keys of its choice and finishes `qF` sees the clients within `qS / 2 ^ b` and terms in `T` of clients whose
requests and verdicts are simulated from `X` without the inputs. -/
def Simulated (S : Suite) (X : S.cl.Sim) (Good : S.P.PkWit → Prop) (b : ℕ) : Prop :=
  ∀ G (α : Type) (env : Comp S.CQ S.CR α) qH qS qF T, env.Cost Suite.CQ.wH qH → env.Cost Suite.CQ.wS qS →
    env.Cost Suite.CQ.wF qF → qH + 2 ^ 38 * qS + 64 * qF ≤ T →
    Close (qS / 2 ^ b + T / 2 ^ num(level) + 12 * T ^ 2 / 2 ^ num(digestBits)) (S.realClients G env)
      (S.idealClients X Good G false env)

end Sylvanite.Numbers
