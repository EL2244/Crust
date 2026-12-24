import JointTest.Statement.Share
import JointTest.Proof.SteerFit
import Common.Tools.ChallengeLaw
/-! # The share of admissible challenges: the parts of the proof

Let `E_j = |c(ζ_j)|²` and `W(E) = E² - 196 E + 4802`. The tested sum less 2401 is the mean `X` of `W(E_j)` over the roots. A polynomial of degree five that lies
below the indicator of the test turns bounds on the first five moments of `X` into a bound on the share. A moment is a sum over tuples of roots. For
five roots that differ up to conjugation, the moments of `c(ζ)` and its conjugate are the coefficients of the exponential of a series of cumulants. A term of
this series counts only if its exponents add up to a multiple of 512. The terms with as many conjugates as values give the main part, which is computed. The
other terms are bounded by counting tuples of roots. -/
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
/-- The Laguerre form of `E^a` for the variance 49. -/
def herm (a : ℕ) (E : ℝ) : ℝ := ∑ m ∈ range (a + 1), (a.choose m) ^ 2 * m.factorial * (-49) ^ m * E ^ (a - m)
def W (E : ℝ) : ℝ := E ^ 2 - 196 * E + 4802

/-! ## Cumulants -/
/-- 256 times the cumulants of a coefficient that is `±1` with the chance `ρ`, as polynomials in `ρ`. The second one is less 49. -/
def cum : ℕ → List ℤ
  | 2 => [-49, 256] | 4 => [0, 256, -768] | 6 => [0, 256, -3840, 7680] | 8 => [0, 256, -16128, 107520, -161280]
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
def hit (v : ℕ) : ℝ := (Nat.descFactorial 49 v : ℝ) / Nat.descFactorial 256 v
/-- The step from independent coefficients to the weight 49. -/
def Λ : ℝ[X] →ₗ[ℝ] ℝ := Polynomial.lsum fun v => hit v • LinearMap.id
def block (P : Deg → Prop) (β : Deg) : ℝ[X] := if P β then (fact β : ℝ)⁻¹ • poly (cum (size β)) else 0
def Moments : Prop := ∀ l ∈ tuples, ∀ z, IsExp (block (Res l)) z → ∀ a, size (diag a) ≤ 20 →
  ∑ c ∈ Ball, ∏ i, herm (a i) (energy c (l i)) = #Ball * (fact (diag a) * Λ (z (diag a)))

/-! ## The comparison with the main part -/
/-- Bounds on the cumulants that multiply. -/
def omega : ℕ → ℚ
  | 2 => 12 | 4 => 1067 / 50 | 6 => 197 / 5 | 8 => 32 | 10 => 627 | 12 => 3600 | 14 => 35000 | 16 => 820000 | 18 => 5500000 | 20 => 370000000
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
def pairs (β : Deg) : ℝ := if Level β then ∏ i, 12 ^ (β i).1 / ((β i).1.factorial : ℝ) else 0
def all : Deg → ℝ := conv pairs fun β => part (size β) / fact β
def twins (γ : Deg) : ℝ := ∑ β ∈ Iic γ, twin β (γ - β) * (big (size β) / fact β) * (big (size (γ - β)) / fact (γ - β))
def Remainder : Prop := ∀ (A : (Fin 5 → Fin 256) → Deg → ℝ) A₀, (∀ l ∈ tuples, IsExp (cap (Res l)) (A l)) → IsExp (cap Level) A₀ →
  ∀ a (D : ℕ), size (diag a) ≤ 20 → (∀ i j, i ≠ j → a i * a j ≤ D) →
    ∑ l ∈ tuples, (A l (diag a) - A₀ (diag a)) ≤ D * 256 ^ 3 * all (diag a) + 256 ^ 4 / 2 * conv twins all (diag a)

/-! ## Powers -/
/-- `W^μ` in the Laguerre forms. -/
def wick : ℕ → List ℕ
  | 0 => [1] | 1 => [0, 0, 1] | 2 => [23059204, 1882384, 48020, 392, 1]
  | 3 => [1107302976080, 189823367328, 6848583588, 88472048, 489804, 1176, 1]
  | 4 => [157922886066743952, 33075582816700032, 1523205973895648, 26846447664960, 222890265864, 952486304, 2132088, 2352, 1]
  | 5 => [35123917286078421944192, 8756435871771899198720, 492222239886919899280, 10955310166806983040, 120288536897522560, 726282281812864,
      2544121977320, 5251851360, 6242600, 3920, 1]
  | _ => []
def Wick : Prop := ∀ μ ≤ 5, ∀ E, W E ^ μ = ∑ a ∈ Iic (2 * μ), (wick μ).getD a 0 * herm a E
/-- A product of powers of `W`, read on a series. -/
def read (μ : Fin 5 → ℕ) (F : Deg → ℝ) : ℝ := ∑ a ∈ Iic fun i => 2 * μ i, (∏ i, ((wick (μ i)).getD (a i) 0 : ℝ)) * (fact (diag a) * F (diag a))
/-- A way in which `m` roots can agree, with its chance, the main part in thousandths, and bounds on the two parts of the remainder. -/
structure Kind where (m : ℕ) (μ : Fin 5 → ℕ) (chance : ℚ) (main : ℤ) (all twins : ℕ)
def kinds : List Kind := [
  ⟨1, ![1, 0, 0, 0, 0], 1 / 1, -58224, 310, 0⟩,
  ⟨2, ![2, 0, 0, 0, 0], 1 / 128, 20441017512, 66227923, 0⟩,
  ⟨2, ![1, 1, 0, 0, 0], 127 / 128, 5483111, 164157, 3644⟩,
  ⟨3, ![3, 0, 0, 0, 0], 1 / 16384, 761624722034489, 7066231202461, 0⟩,
  ⟨3, ![2, 1, 0, 0, 0], 381 / 16384, -964679749161, 28567671283, 466202589⟩,
  ⟨3, ![1, 1, 1, 0, 0], 8001 / 8192, -667972423, 286190209, 50667183⟩,
  ⟨4, ![4, 0, 0, 0, 0], 1 / 2097152, 88263998489767516748, 1602498428844218503, 0⟩,
  ⟨4, ![3, 1, 0, 0, 0], 127 / 524288, -22536963990046426, 3757016526789719, 127446605744616⟩,
  ⟨4, ![2, 2, 0, 0, 0], 381 / 2097152, 380809686043807115, 5357943349817641, 63248081198101⟩,
  ⟨4, ![2, 1, 1, 0, 0], 24003 / 524288, 53833951843876, 41675401651836, 6475155769507⟩,
  ⟨4, ![1, 1, 1, 1, 0], 1000125 / 1048576, 58721850775, 2169394852099, 345113173979⟩,
  ⟨5, ![5, 0, 0, 0, 0], 1 / 268435456, 15087612606585026683114304, 582904790215693026715346, 0⟩,
  ⟨5, ![4, 1, 0, 0, 0], 635 / 268435456, -1776612097786068090817, 1035132529060396855222, 54572771516171576065⟩,
  ⟨5, ![3, 2, 0, 0, 0], 635 / 134217728, 12594454472749936719883, 660013118802683348467, 17469877444472809270⟩,
  ⟨5, ![3, 1, 1, 0, 0], 40005 / 67108864, -997899296595810894, 8797355634128018280, 1555862492355443738⟩,
  ⟨5, ![2, 2, 1, 0, 0], 120015 / 134217728, -12528944644151228629, 6342875758004829534, 886179434796530669⟩,
  ⟨5, ![2, 1, 1, 1, 0], 5000625 / 67108864, 447661836361040, 349211477269304446, 52776922109448073⟩,
  ⟨5, ![1, 1, 1, 1, 1], 31003875 / 33554432, 17165247574085, 42966166250438414, 3465706473132128⟩]
def Powers : Prop := ∀ (g : Fin 256 → ℝ), (∀ j, g j.rev = g j) → ∀ m, 1 ≤ m → m ≤ 5 →
  avg g ^ m = ((kinds.filter (·.m = m)).map fun k => k.chance * ((∑ l ∈ tuples, ∏ i, g (l i) ^ k.μ i) / #tuples)).sum
def Mains : Prop := ∀ z₀, IsExp (block Level) z₀ → ∀ k ∈ kinds, |read k.μ (fun α => Λ (z₀ α)) - k.main / 1000| ≤ 1 / 1000
def Rests : Prop := ∀ k ∈ kinds, read k.μ all ≤ k.all ∧ read k.μ (conv twins all) ≤ k.twins

end JointTest.Share
