import Graupel.Proof.Delivery.HintPlan
/-! # Graupel: a larger factor for the hint

Two steps of the first bound are sharpened. For all but 31 of the other offsets, the difference of two offsets fixes the
parity of only 8 places in each polynomial, since 1 - X ^ 8 lies in the ideal of 1 - X ^ j when 16 does not divide j. And
a heavy hint is counted by pairs of hints, which are independent in different polynomials. -/
noncomputable section
namespace Graupel.Luck.Hint.More
open Classical Finset Function Common Graupel.Live
open scoped BigOperators

/-- The offsets agree in the second column, and differ by a multiple of 16 in the first. -/
def Near (k k' : Fin 8192) : Prop := k.val / 512 = k'.val / 512 ∧ k.val % 16 = k'.val % 16
/-- The chance that 1,488 values of down and 48 values of par add up to at most x. -/
def cdfMix (x : ℕ) : ℝ := 𝔼 d : (Fin 1488 → Fin 1024) × (Fin 48 → Fin 512), ind (∑ i, down (d.1 i) + ∑ i, par (d.2 i) ≤ x)
def bothMix (T : ℕ) : ℝ := 𝔼 d : Place → Fin 1024, ind (∑ i, up (d i) ≤ T) * cdfMix (∑ i, up (d i))
/-- A table read as a function of the distance from the edge of a bucket. -/
def tabled (tab : List ℕ) (d : ℕ) : ℝ := tab.getD (min d 122) 0 / 10 ^ 12

/-! ## The parts -/
def PairsFar : Prop := ∀ S k k' T, ¬ Near k k' →
  𝔼 m : Model, ind (coarse (digits S m k) ≤ T ∧ fine (digits S m k') ≤ coarse (digits S m k)) ≤ 1.456 * bothMix T
/-- Over the key t, the mean of the bound of Geometry for ψ, and the mean of its square, lie below parabolas. -/
def SmoothBy (ψ : ℕ → ℝ) (α β : ℝ) : Prop := ∀ (c : Challenge) (i : Place) (x : ℝ), GoodChallenge c →
  𝔼 t : Point, 16 / q * climb ψ (|x - scale c (low t) i| + 260) ≤ α + β * x ^ 2
def SquareBy (ψ : ℕ → ℝ) (a b : ℝ) : Prop := ∀ (c : Challenge) (i : Place) (x : ℝ), GoodChallenge c →
  𝔼 t : Point, (16 / q * climb ψ (|x - scale c (low t) i| + 260)) ^ 2 ≤ a + b * x ^ 2
/-- The chance that h holds, given two places, is at most K times a product. -/
def EnvelopeTwo (T : ℕ) (ψ : ℕ → ℝ) (K : ℝ) : Prop := ∀ d d',
  cdf up 1534 (T - ((122 - d) ^ 2 + 3) / 4 - ((122 - d') ^ 2 + 3) / 4) ≤ K * ψ d * ψ d'
/-- The chance that h holds and two coefficients take hints. -/
def WeightedTwo (T : ℕ) (α β a b K : ℝ) : Prop := ∀ S V c k (i j : Place), i ≠ j → GoodChallenge c →
  let x (i : Place) : ℝ := V i ^ 2 + (#S + 2) * 65536
  𝔼 m : Model, ind (coarse (digits S m k) ≤ T ∧ hints S V c m k i ∧ hints S V c m k j) ≤
    1.0002 * K * if i.divNat = j.divNat then a + b * (x i + x j) / 2 else (α + β * x i) * (α + β * x j)
def WeighsTwo : Prop := ∀ T ψ α β a b K, Monotone ψ → (∀ d, 0 ≤ ψ d) → 0 ≤ α → 0 ≤ β → 0 ≤ a → 0 ≤ b → 0 ≤ K → Geometry →
  EnvelopeTwo T ψ K → SmoothBy ψ α β → SquareBy ψ a b → WeightedTwo T α β a b K

/-! ## The numbers -/
def level : ℕ := 337000
/-- Upper bounds of slope level d, in units of 10 ^ -12. -/
def table : List ℕ := [9345127, 9440846, 9539111, 9635074, 9733599, 9829745, 9928470, 10024738, 10123601, 10219928, 10318866,
  10415190, 10514138, 10610393, 10709287, 10805408, 10904182, 11000103, 11098689, 11194343, 11292675, 11387993,
  11486001, 11580916, 11678532, 11772973, 11870127, 11964026, 12060647, 12153934, 12249953, 12342556, 12437901,
  12529751, 12624351, 12715376, 12809160, 12899289, 12992186, 13081349, 13173286, 13261412, 13352319, 13439337,
  13529142, 13614982, 13703615, 13788206, 13875597, 13958870, 14044947, 14126833, 14211528, 14291958, 14375202,
  14454109, 14535833, 14613149, 14693287, 14768947, 14847432, 14921369, 14998136, 15070287, 15145271, 15215573,
  15288711, 15357103, 15428333, 15494754, 15564015, 15628406, 15695639, 15757943, 15823090, 15883250, 15946256,
  16004218, 16065028, 16120740, 16179300, 16232711, 16288971, 16340032, 16393943, 16442606, 16494121, 16540342,
  16589415, 16633151, 16679739, 16720949, 16765011, 16803656, 16845154, 16881197, 16920095, 16953502, 16989764,
  17020504, 17054099, 17082142, 17113040, 17138359, 17166533, 17189104, 17214529, 17234329, 17256983, 17273993,
  17293857, 17308059, 17325116, 17336496, 17350731, 17359277, 17370678, 17376381, 17384939, 17387793, 17393502,
  17393502, 17396356]
def alpha : ℝ := 3.0262 / 10 ^ 7
def beta : ℝ := 5.2886 / 10 ^ 16
def alpha₂ : ℝ := 1.4468 / 10 ^ 13
def beta₂ : ℝ := 1.1054 / 10 ^ 21
def Counts : Prop := 0.1364 ≤ 8192 * cdf up 1536 level ∧ bothMix level ≤ 1.528 / 10 ^ 10 ∧ both level ≤ 3.095 / 10 ^ 10 ∧
  (∀ d, slope level d ≤ tabled table d) ∧ EnvelopeTwo level (tabled table) 60020
def Smooths : Prop := SmoothBy (tabled table) alpha beta ∧ SquareBy (tabled table) alpha₂ beta₂
/-- The mean number of offsets for which h holds, less the pairs. -/
def lead : ℝ := 0.1364 * (1 - 1536 / q) - 8192 * 1.456 * (8160 * (1.528 / 10 ^ 10) + 31 * (3.095 / 10 ^ 10))
/-- The factor for at most n signers and a second part of square at most L, by single hints and by pairs of hints. -/
def factor (n : ℕ) (L : ℝ) : ℝ := lead - 8192 / 56 * 1.0001 * (1536 * alpha + beta * (L + 1536 * (n + 1) * 65536))
def factorTwo (n : ℕ) (L : ℝ) : ℝ := let x := L + 1536 * (n + 1) * 65536
  lead - 8192 / 3080 * (1.0002 * 60020) * (5 / 6 * (1536 * alpha + beta * x) ^ 2 + 255 * (1536 * alpha₂ + beta₂ * x))
def Joined : Prop := Modelled → Single → Pairs → PairsFar → Counts → Weighted level alpha beta →
  WeightedTwo level alpha beta alpha₂ beta₂ 60020 → ∀ n L, Hinted n L (factor n L) ∧ Hinted n L (factorTwo n L)
end Graupel.Luck.Hint.More
