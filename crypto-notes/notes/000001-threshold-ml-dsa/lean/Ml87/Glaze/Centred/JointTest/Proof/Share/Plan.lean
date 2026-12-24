import Ml87.Glaze.Centred.JointTest.Statement.Share
import Ml87.Glaze.Centred.JointTest.Proof.SteerFit
import Ml87.Glaze.Common.Tools.ChallengeLaw
-- A copy of `Glaze.Centred.JointTest.Proof.Share.Plan` at the constants of ML-DSA-87.
/-! # The share of admissible challenges: the parts of the proof -/
noncomputable section
namespace JointTest.Share
open Common Finset Classical Polynomial Glaze

/-! ## Series in ten variables -/
/-- The numbers of values and of conjugates, at each of five roots. -/
abbrev Deg := Fin 5 → ℕ × ℕ
def size (α : Deg) : ℕ := ∑ i, ((α i).1 + (α i).2)
def fact (α : Deg) : ℕ := ∏ i, ((α i).1.factorial * (α i).2.factorial)
def skew (α : Deg) (i : Fin 5) : ℤ := (α i).1 - (α i).2
def Level (α : Deg) : Prop := ∀ i, (α i).1 = (α i).2
def diag (a : Fin 5 → ℕ) : Deg := fun i => (a i, a i)
section
variable {R : Type} [CommRing R]
def conv (f g : Deg → R) (α : Deg) : R := ∑ β ∈ Iic α, f β * g (α - β)
/-- `z = exp k` up to degree 20, by the equation for the total degree. -/
def IsExp (k z : Deg → R) : Prop := z 0 = 1 ∧ ∀ α, size α ≤ 20 → (size α : R) * z α = conv (fun β => (size β : R) * k β) z α
end
def HasExp : Prop := (∀ k : Deg → ℝ, ∃ z, IsExp k z) ∧ ∀ k : Deg → ℝ[X], ∃ z, IsExp k z

/-! ## Roots -/
def energy (c : Chal) (j : Fin 256) : ℝ := ‖value (fun k => (c k : ℝ)) j‖ ^ 2
/-- Five roots that differ up to conjugation. -/
def tuples : Finset (Fin 5 → Fin 256) := {l | ∀ i j, i ≠ j → l i ≠ l j ∧ l i ≠ (l j).rev}
def Res (l : Fin 5 → Fin 256) (β : Deg) : Prop := (512 : ℤ) ∣ ∑ i, skew β i * (2 * (l i).val + 1)
/-- The Laguerre form of `E^a` for the variance 60. -/
def herm (a : ℕ) (E : ℝ) : ℝ := ∑ m ∈ range (a + 1), (a.choose m) ^ 2 * m.factorial * (-60) ^ m * E ^ (a - m)
def W (E : ℝ) : ℝ := E ^ 2 - 240 * E + 7200

/-! ## Cumulants -/
/-- 256 times the cumulants of a coefficient that is `±1` with the chance `ρ`, as polynomials in `ρ`. The second one is less 60. -/
def cum : ℕ → List ℤ
  | 2 => [-60, 256] | 4 => [0, 256, -768] | 6 => [0, 256, -3840, 7680] | 8 => [0, 256, -16128, 107520, -161280]
  | 10 => [0, 256, -65280, 1128960, -4838400, 5806080]
  | 12 => [0, 256, -261888, 10813440, -101122560, 319334400, -319334400]
  | 14 => [0, 256, -1048320, 99939840, -1845043200, 11623772160, -29059430400, 24908083200]
  | 16 => [0, 256, -4194048, 909941760, -31619427840, 357015859200, -1685446963200, 3487131648000, -2615348736000]
  | 18 => [0, 256, -16776960, 8231416320, -525019622400, 10063695882240, -80311962931200, 302334313881600, -533531142144000, 355687428096000]
  | 20 => [0, 256, -67108608, 74250516480, -8573173701120, 270493103462400, -3444733939046400, 21078714488832000, -65891096054784000,
      101370917007360000, -60822550204416000]
  | _ => []
def poly : List ℤ → ℝ[X] | [] => 0 | a :: p => C (a : ℝ) + X * poly p
/-- The chance that `v` given places are all nonzero. -/
def hit (v : ℕ) : ℝ := (Nat.descFactorial 60 v : ℝ) / Nat.descFactorial 256 v
/-- The step from independent coefficients to the weight 60. -/
def Λ : ℝ[X] →ₗ[ℝ] ℝ := Polynomial.lsum fun v => hit v • LinearMap.id
def block (P : Deg → Prop) (β : Deg) : ℝ[X] := if P β then (fact β : ℝ)⁻¹ • poly (cum (size β)) else 0
def Moments : Prop := ∀ l ∈ tuples, ∀ z, IsExp (block (Res l)) z → ∀ a, size (diag a) ≤ 20 →
  ∑ c ∈ Ball, ∏ i, herm (a i) (energy c (l i)) = #Ball * (fact (diag a) * Λ (z (diag a)))

/-! ## The comparison with the main part -/
/-- Bounds on the cumulants that multiply. -/
def omega : ℕ → ℚ
  | 2 => 14 | 4 => 92 / 5 | 6 => 547 / 10 | 8 => 91 | 10 => 612 | 12 => 8550 | 14 => 30100 | 16 => 2830000 | 18 => 30000000 | 20 => 19000000
  | _ => 0
def cap (P : Deg → Prop) (β : Deg) : ℝ := if P β then omega (size β) / fact β else 0
def Compare : Prop := ∀ l z z₀ A A₀, IsExp (block (Res l)) z → IsExp (block Level) z₀ → IsExp (cap (Res l)) A → IsExp (cap Level) A₀ →
  ∀ α, size α ≤ 20 → |Λ (z α) - Λ (z₀ α)| ≤ A α - A₀ α

/-! ## Counts of tuples -/
def spread (β : Deg) : ℕ := ∑ i, (skew β i).natAbs
/-- The signs agree or are opposite, at two roots or more, and both terms can count. -/
def Aligned (β β' : Deg) : Prop := ((∀ i, (skew β' i).sign = (skew β i).sign) ∨ ∀ i, (skew β' i).sign = -(skew β i).sign) ∧
  2 ≤ #{i | skew β i ≠ 0} ∧ 4 ≤ spread β ∧ 4 ≤ spread β'
def twin (β β' : Deg) : ℕ := if Aligned β β' then (if ∃ i, Odd (skew β i) ∨ Odd (skew β' i) then 1 else size β / 2) else 0
def Parallel (β β' : Deg) : Prop := ∀ i j, skew β i * skew β' j = skew β j * skew β' i
def Counts : Prop := #tuples = 256 * 254 * 252 * 250 * 248 ∧
  (∀ l ∈ tuples, ∀ β, size β ≤ 20 → ¬ Level β → Res l β → 4 ≤ size β) ∧
  (∀ β β', size β ≤ 20 → size β' ≤ 20 → ¬ Level β → ¬ Level β' → Parallel β β' →
    #{l ∈ tuples | Res l β ∧ Res l β'} ≤ twin β β' * 256 ^ 4) ∧
  ∀ a (D : ℕ) β β', (∀ i j, i ≠ j → a i * a j ≤ D) → β + β' ≤ diag a → ¬ Parallel β β' → #{l ∈ tuples | Res l β ∧ Res l β'} ≤ D * 256 ^ 3

/-! ## The remainder -/
def big (n : ℕ) : ℚ := if 4 ≤ n then omega n else 0
/-- The weight of all partitions of `n` points into blocks of four or more. -/
def part (n : ℕ) : ℚ := if n = 0 then 1 else ∑ j ∈ (range n).attach, (n - 1).choose j * big (j + 1) * part (n - 1 - j)
decreasing_by have := mem_range.1 j.2; omega
def pairs (β : Deg) : ℝ := if Level β then ∏ i, 14 ^ (β i).1 / ((β i).1.factorial : ℝ) else 0
def all : Deg → ℝ := conv pairs fun β => part (size β) / fact β
def twins (γ : Deg) : ℝ := ∑ β ∈ Iic γ, twin β (γ - β) * (big (size β) / fact β) * (big (size (γ - β)) / fact (γ - β))
def Remainder : Prop := ∀ (A : (Fin 5 → Fin 256) → Deg → ℝ) A₀, (∀ l ∈ tuples, IsExp (cap (Res l)) (A l)) → IsExp (cap Level) A₀ →
  ∀ a (D : ℕ), size (diag a) ≤ 20 → (∀ i j, i ≠ j → a i * a j ≤ D) →
    ∑ l ∈ tuples, (A l (diag a) - A₀ (diag a)) ≤ D * 256 ^ 3 * all (diag a) + 256 ^ 4 / 2 * conv twins all (diag a)

/-! ## Powers -/
/-- `W^μ` in the Laguerre forms. -/
def wick : ℕ → List ℕ
  | 0 => [1] | 1 => [0, 0, 1] | 2 => [51840000, 3456000, 72000, 480, 1]
  | 3 => [3732480000000, 522547200000, 15396480000, 162432000, 734400, 1440, 1]
  | 4 => [798153523200000000, 136519188480000000, 5134399488000000, 73903104000000, 501085440000, 1748736000, 3196800, 2880, 1]
  | 5 => [266167269457920000000000, 54190593146880000000000, 2487726286848000000000, 45217950105600000000, 405466767360000000, 1999315353600000, 5719507200000, 9642240000, 9360000, 4800, 1]
  | _ => []
def Wick : Prop := ∀ μ ≤ 5, ∀ E, W E ^ μ = ∑ a ∈ Iic (2 * μ), (wick μ).getD a 0 * herm a E
/-- A product of powers of `W`, read on a series. -/
def read (μ : Fin 5 → ℕ) (F : Deg → ℝ) : ℝ := ∑ a ∈ Iic fun i => 2 * μ i, (∏ i, ((wick (μ i)).getD (a i) 0 : ℝ)) * (fact (diag a) * F (diag a))
/-- A way in which `m` roots can agree, with its chance, the main part in thousandths, and bounds on the two parts of the remainder. -/
structure Kind where (m : ℕ) (μ : Fin 5 → ℕ) (chance : ℚ) (main : ℤ) (all twins : ℕ)
def kinds : List Kind := [
  ⟨1, ![1, 0, 0, 0, 0], 1 / 1, -73882, 411, 0⟩,
  ⟨2, ![2, 0, 0, 0, 0], 1 / 128, 46808994446, 140020447, 0⟩,
  ⟨2, ![1, 1, 0, 0, 0], 127 / 128, 10559122, 243859, 2709⟩,
  ⟨3, ![3, 0, 0, 0, 0], 1 / 16384, 2724948010188509, 21468938306033, 0⟩,
  ⟨3, ![2, 1, 0, 0, 0], 381 / 16384, -2729696595284, 70531932292, 513016512⟩,
  ⟨3, ![1, 1, 1, 0, 0], 8001 / 8192, -2060177631, 353573255, 51715089⟩,
  ⟨4, ![4, 0, 0, 0, 0], 1 / 2097152, 489311730148087362681, 7029032763394288999, 0⟩,
  ⟨4, ![3, 1, 0, 0, 0], 127 / 524288, -90511016217408596, 12317085546322373, 204425999475196⟩,
  ⟨4, ![2, 2, 0, 0, 0], 381 / 2097152, 1988808329537200669, 21887432580533231, 100032642005922⟩,
  ⟨4, ![2, 1, 1, 0, 0], 24003 / 524288, 220741128651480, 80574929658023, 9459754323029⟩,
  ⟨4, ![1, 1, 1, 1, 0], 1000125 / 1048576, 321869930965, 2193706536087, 418143400473⟩,
  ⟨5, ![5, 0, 0, 0, 0], 1 / 268435456, 130778077839863399608484891, 3666982710784998875195330, 0⟩,
  ⟨5, ![4, 1, 0, 0, 0], 635 / 268435456, -9210624867468768603193, 4529567441200084704597, 126197529948337608232⟩,
  ⟨5, ![3, 2, 0, 0, 0], 635 / 134217728, 102459742143914442317682, 3621420203376326319729, 39397979576637745084⟩,
  ⟨5, ![3, 1, 1, 0, 0], 40005 / 67108864, -9014610011989236254, 20334182028899687088, 3108207410364755346⟩,
  ⟨5, ![2, 2, 1, 0, 0], 120015 / 134217728, -74255461084947851023, 19438080039468253591, 1786143650917561748⟩,
  ⟨5, ![2, 1, 1, 1, 0], 5000625 / 67108864, 4544227756824433, 480741806427948123, 85311352612212932⟩,
  ⟨5, ![1, 1, 1, 1, 1], 31003875 / 33554432, 101727666383304, 39266009220119935, 3642673857471848⟩]
def Powers : Prop := ∀ (g : Fin 256 → ℝ), (∀ j, g j.rev = g j) → ∀ m, 1 ≤ m → m ≤ 5 →
  avg g ^ m = ((kinds.filter (·.m = m)).map fun k => k.chance * ((∑ l ∈ tuples, ∏ i, g (l i) ^ k.μ i) / #tuples)).sum
def Mains : Prop := ∀ z₀, IsExp (block Level) z₀ → ∀ k ∈ kinds, |read k.μ (fun α => Λ (z₀ α)) - k.main / 1000| ≤ 1 / 1000
def Rests : Prop := ∀ k ∈ kinds, read k.μ all ≤ k.all ∧ read k.μ (conv twins all) ≤ k.twins

end JointTest.Share
