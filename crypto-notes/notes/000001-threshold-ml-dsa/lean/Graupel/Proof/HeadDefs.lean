import Common.Laws
import Graupel.Statement.RejectionSimulator
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Real

def mass (n : ℕ) (x : ℤ) : ℝ := uniformMean fun φ : UnitDraws n => if unitSum φ = x then 1 else 0
def smooth (φ : UnitDraws 219) : ℤ :=
  ∑ i, (if i.val < 40 then 1 else if i.val < 80 then 300 else if i.val < 120 then 90000 else 385727) * unitValue (φ i)
def coinLaw (a : ℤ) : ℝ := uniformMean fun φ : UnitDraws 223 × UnitDraws 123 =>
  if 17365 * unitSum φ.1 ^ 2 + 31483 * unitSum φ.2 ^ 2 ≡ a [ZMOD P4] then 1 else 0
def blur (D : ℤ → ℝ) (a : ℤ) : ℝ := uniformMean fun φ => D (a - smooth φ)
def hat (D : ℤ → ℝ) (k : ℕ) : ℂ := ∑ b ∈ range P4, D b * cis (angleOf k * b)

def mixOne : List ℤ := [-26865171579628723151943192, 328706063365979446698937643, -1821793420809206460292664314,
  5313959629709052089558281493, -8872910690529808680719863292, 1008316461726950112457434257657,
  -4191229933694649958976432493, 900124173138779959308938739, 136434757583466973065940325,
  -93101229340373383910781704, 11117926080603537486886639]
def mixTwo : List ℤ := [-501807768890912199790552699, 5941846249728852217322884993, -31550896495118624380195229329,
  89957159835480272444334258778, -147778765920342467824767772639, 1141516186648074862400661380289,
  -72421561055383769875967495760, 11348835257420252059219113483, 6034261200349884546798625435,
  -2861744176637906353302139787, 315582391220440876977009074]
def beta : List ℤ := [999999999995958298003740756668, 7154600616863723465, -3167630193285597447, -4355187804522309435,
  6400457850813655695, -1852217728681629486, -141407545141306538, 3121387560612195, -34826389148201, 237847447168,
  1193759505]
def gam : List ℤ := [999999999996085484896926341074, 7222725463529708543, -3106965110296566835, -4344075716000620676,
  6351814102871182642, -1855114732996677436, -141341582306397196, 3120642854708298, -34821130632945, 237873474894,
  1193759505]
def co (cs : List ℤ) (j : ℕ) : ℚ := cs.getD j 0 / 10 ^ 30
def poly {𝕜 : Type} [DivisionRing 𝕜] (cs : List ℤ) (x : 𝕜) : 𝕜 := ∑ j ∈ range 11, (co cs j : 𝕜) * x ^ j

def mix (cs : List ℤ) (A : ℕ) (x : ℤ) : ℝ := (√(π * natScale / A))⁻¹ *
  ∑ r ∈ range 11, (co cs r : ℝ) * exp (-(A * x ^ 2 * (1 + ((r : ℝ) - 5) / 128) / natScale))
def zed (k : ℕ) : ℂ := (1 - Complex.I * (angleOf k * natScale : ℝ))⁻¹
def lattice (k : ℕ) : ℝ := 32 / 10 * exp (-(19000000 / (11 / 10 + (angleOf k * natScale) ^ 2))) +
  22 / 10 * exp (-(34400000 / (11 / 10 + (angleOf k * natScale) ^ 2)))
def rising (x : ℝ) : ℝ := ∑ j ∈ range 11, (co gam j : ℝ) * ∏ i ∈ range j, (x + ((i : ℝ) + 1) / natScale) / ((i : ℝ) + 1)
def plain (x : ℝ) : ℝ := ∑ j ∈ range 11, (co gam j : ℝ) * x ^ j / j.factorial
def slope (x : ℝ) : ℝ := ∑ j ∈ range 10, (co gam (j + 1) : ℝ) * x ^ j / j.factorial
def base : ℝ := 1 / (natScale * (1 - exp (-(769 ^ 4 / natScale))))
def shape (b : ℤ) : ℝ := base * exp (-(b / natScale)) * rising (b / natScale) - if b = 0 then 1 / (2 * natScale) else 0
def model (a : ℤ) : ℝ := shape (a % P4)
def lift : ℝ := uniformMean fun φ => exp (smooth φ / natScale)
def tau : ℝ := P4 / (4096 * natScale)

def scale : ℝ := base * lift
end Graupel.Proof.Head
