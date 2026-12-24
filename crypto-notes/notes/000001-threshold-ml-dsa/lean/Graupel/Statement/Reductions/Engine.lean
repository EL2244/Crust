import Common.Laws
import Graupel.Statement.Reductions.Draws
import Graupel.Statement.Reductions.OffsetPick
import Graupel.Statement.Rejection
import Graupel.Statement.Table
/-! # Graupel's reductions: the values in the clear, as an interface

The layers on the ideal signer read the scheme's values in the clear through the structure `Engine`, which
`Graupel.Statement.Reductions.Instance` fills with the real functions. The file also defines the simulated outcome of
an attempt, `Engine.mock`, from which the key-only forger draws. In the code `l` is the opened value v, `γ` is Γ,
`dev` holds the widths of the honest parties' summed noise, and `u` is an amount that is subtracted from the centre of
the response. The vector κ x is `scaledNonce` of the nonce x. -/
open Common Graupel.Proof.Signer Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Sign
open Classical Finset Function MeasureTheory
open Graupel (Key)
open Graupel (RealPair chance)
open Graupel.Proof.Figures (gaussAt coin)
open scoped ENNReal

attribute [instance] Rows.ring Rows.finite
/-- What the ideal signer reads of the scheme in the clear. `inputs` gives a block's residues from the generator's seed
and the streams, and `maps` are the step maps, with values in `Val`. `nonce` gives the nonce x at a position of a
block, and `gate` is the rejection test, which gives v and the accept bit at each range of v. `centre` is the real
vector that Γ rounds. `P0` and `g` are the simulator's distribution of v and its rate of acceptance. `main` and `sub`
are the rows under the evaluation key sk and under the opening key ok. `key` reads the generator's seed from the
secret of `main`, `pay` gives the payloads under sk, and `feed` gives the payloads under ok that come from sk and s₁.
No layer of the claims reads these last three fields. -/
structure Engine where
  (Val : Type) (maps : Fin 4 → ZP × ZP → Val) (inputs : GeneratorSeed → Streams → Residues)
  (nonce : (Site → Fin 8 → Fin 4 → Val) → Fin 7 → Pair)
  (gate : (Site → Fin 8 → Fin 4 → Val) → Fin 7 → Challenge → Pair → Gamma → Fin P4 × (Fin 32 → Bool))
  (centre : Pair → Fin 128 → ℝ) (P0 : PMF (Fin P4)) (g : Fin P4 → ℝ)
  (main sub : Rows) (key : main.Sec → GeneratorSeed) (pay : main.Sec → Pair → Gamma → main.R) (feed : main.Sec → Vec 5 ℤ → sub.R)
variable (E : Engine)
/-- A block in the clear: the outputs of the step maps at all slots. -/
abbrev Engine.Block := Site → Fin 8 → Fin 4 → E.Val
/-- The block of the generator's seed `K` and the streams `α`. -/
def Engine.generate (K : GeneratorSeed) (α : Streams) : E.Block := fun j t π => E.maps π (E.inputs K α j t π)
/-- A fresh block: the step maps read 61,440 uniform pairs of residues. -/
def Engine.dist : PMF E.Block := (unif Residues).map fun φ j t π => E.maps π (φ j t π)

/-- The row of parameters for the pick of offsets. Only its margin 122 is read. -/
def row : Signer.Row := Class.c32.row
/-- The first 48 bytes of a hash value, which form the commitment hash c~. -/
def short (o : Out) : Seed := fun i => o (i.castLE (by decide))

/-- How an attempt is answered, from a block, a position in it, a challenge, the widths of the noise and the amount that
is subtracted from the centre of the response. -/
abbrev Engine.Shot := E.Block → Fin 7 → Challenge → ℝ × ℝ → RealPair → PMF Outcome
/-- The real attempt: the rejection test decides, and the response is centred at κ x + c s - u. Used in the proof alone. -/
def Engine.shot (s : Pair) (γ : Gamma) : E.Shot := fun b k c dev u =>
  let v := E.gate b k c s γ; outcome v.1 (v.2 (rangeOf v.1)) dev (scaledNonce (E.nonce b k) + challengeTimes c s - u)
/-- The simulated v and accept bit: v is drawn from `P0`, and the bit is true with chance g(v) exp(-⟨e(c), r⟩ / L), cut at
1. Here e(c) is `autocorrelation c`, 1 / L is `Rejection.slope`, and the vector `r` stands for the rounding error of
Γ. -/
def Engine.flag (r : Fin 128 → ℝ) (c : Challenge) : PMF (Fin P4 × Bool) := E.P0.bind fun l =>
  (Figures.coin (E.g l * Real.exp (-Rejection.slope * ∑ k, autocorrelation c k * r k))).map (l, ·)
/-- The simulated attempt, which reads neither s nor Γ: v and the accept bit come from `flag`, and on accept the response
is centred at κ x - u. Its noise is that of `noisyResponse`: a continuous Gaussian moves the centre, and a discrete
Gaussian draws at the width that is left. -/
def Engine.mock (r : Fin 128 → ℝ) : E.Shot := fun b k c dev u =>
  (E.flag r c).bind fun v => outcome v.1 v.2 dev (scaledNonce (E.nonce b k) - u)
/-- The rounding error of Γ, which is Γ less its centre. Used in the proof alone. -/
def Engine.rounding (s : Pair) (γ : Gamma) (k : Fin 128) : ℝ := γ k - E.centre s k
end Graupel.Proof.Sign
