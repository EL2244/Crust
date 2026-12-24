import Graupel.Proof.Delivery.IdealSpec
/-! # Graupel: the steered hint is light with a chance bounded from below

The challenge of rank 0 belongs to the offset of least score among N = 8,192. For a key and shares in a typical set, the
point w, the key t and the first two columns of A are uniform and independent over A and the pads. Let h say that the
score of one offset, rounded up to a grid of 4, is at most T. Any two offsets are nearly independent, so the best offset
has at most 55 hints with chance at least N times the mean of h (1 - weight / 56), less N ^ 2 times the chance that h
holds and a second offset scores no more. The mean of h times the weight is bounded through the law of c t0 and the
square of the rest of the second part. -/
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset Function Common Graupel.Live
open scoped BigOperators

abbrev Point := Vec 6 Fq
abbrev Place := Fin (6 * 256)
def ind (p : Prop) : ℝ := if p then 1 else 0

/-! ## The typical set and the claim -/
/-- The first two columns of A, A y and A s can take any four values together. -/
def Spans (y s : Vec 5 Fq) : Prop := Surjective fun A : Mat => (column A 0, column A 1, A.app y, A.app s)
/-- The second part y2 + c s2, over the integers. -/
def rest (S : Finset Party) (s : Pair) (c : Challenge) (y : Party → Pair) : Vec 6 ℤ := ∑ j ∈ S, (y j).2 + scale c s.2
def Typical (L : ℝ) (S : Finset Party) (s : Pair) (c : Challenge) (y : Party → Pair) : Prop :=
  Spans (∑ j ∈ S, modq (y j).1) (modq s.1) ∧ ∑ i, (rest S s c y i : ℝ) ^ 2 ≤ L
/-- For each good challenge, key and shares in the typical set, the hint of rank 0 is light with chance κ or more over A
and the pads. -/
def Hinted (n : ℕ) (L κ : ℝ) : Prop := ∀ (S : Finset Party) (s : Pair) (c : Challenge) (y : Party → Pair), S.Nonempty →
  #S ≤ n → GoodChallenge c → Typical L S s c y →
  κ ≤ 𝔼 x : Mat × (Party → Point), ind (weight (responseClear S x.1 s y x.2 0 c).h ≤ 55)
/-- For each nonce, the condition on the span fails with chance at most δ over the key and the noise of the first part. -/
def SpansOften (δ : ℝ) : Prop := ∀ (S : Finset Party) (x : Pair) (u' : Party → Use.Coins .narrowNoise), S.Nonempty →
  Ideal.chance (do let s ← testedKey; let u ← unif (Party → Use.Coins .wideNoise); pure (s, u))
    (fun z => ¬ Spans (∑ j ∈ S, modq (sharesClear S x z.2 u' j).1) (modq z.1.1)) ≤ δ
/-- For each key and good challenge, the second part is long with chance at most δ over the residues and the noise. -/
def ShortOften (n : ℕ) (L δ : ℝ) : Prop := ∀ (S : Finset Party) (k : Fin 7) (s : Pair) (c : Challenge)
  (u : Party → Use.Coins .wideNoise), S.Nonempty → #S ≤ n → s ∈ testedKey.support → GoodChallenge c →
  Ideal.chance (do let φ ← unif Residues; let u' ← unif (Party → Use.Coins .narrowNoise); pure (φ, u'))
    (fun z => L < ∑ i, (rest S s c (sharesClear S (nonce (Ideal.plainBlock z.1) k) u z.2) i : ℝ) ^ 2) ≤ δ

/-! ## The model: independent uniform points -/
/-- The padded point of the least signer, those of the others, the first two columns of A, and the key t. -/
abbrev Model := Point × (Party → Point) × Point × Point × Point
variable (S : Finset Party) (V : Vec 6 ℤ) (c : Challenge) (m : Model) (k : Fin 8192)
/-- The rounded point at offset k, where S holds the signers other than the least. -/
def digits : Rounded := round14 m.1 + ∑ j ∈ S, round14 (m.2.1 j) +
  round14 (rot (k.val : ZMod 512) m.2.2.1) + round14 (rot (k.val / 512 : ℕ) m.2.2.2.1)
/-- The low part t0 of the key. -/
def low (t : Point) : Vec 6 ℤ := fun i => (Standards.Fips204.Power2Round (t i)).2
theorem low_fun : low = fun t i => modpm (t i).val 8192 := by funext t i; rw [low, Standard.power2Round_eq]
theorem low_form (t : Vec 6 Fq) (i) : low t i = modpm (t i).val 8192 := congrFun₂ low_fun t i
/-- The point A z - c t1 2 ^ 13 at offset k, where V is the second part y2 + c s2. -/
def point : Point := m.1 + ∑ j ∈ S, m.2.1 j + rot (k.val : ZMod 512) m.2.2.1 + rot (k.val / 512 : ℕ) m.2.2.2.1 -
  modq (V - scale c (low m.2.2.2.2))
def hints : Vec 6 Bool := fun i => useHint false (point S V c m k i) ≠ roundedHigh (digits S m k) i
def score (D : Rounded) : ℤ := Proof.Signer.score Proof.Sign.row D
/-- Some offset has the least score alone, and a light hint. -/
def Wins : Prop := ∃ k, (∀ k' ≠ k, score (digits S m k) < score (digits S m k')) ∧ weight (hints S V c m k) ≤ 55

/-! ## Scores and counts -/
/-- The place of a digit in its bucket of 1,024. -/
def place (x : ZMod (2 ^ 14)) : Fin 1024 := .ofNat _ (x + 512).val
/-- The score of one place, and the same on a grid of 4, rounded up and down. -/
def pen (p : Fin 1024) : ℕ := (122 - min p.val (1024 - p.val)) ^ 2
def up (p : Fin 1024) : ℕ := (pen p + 3) / 4
def down (p : Fin 1024) : ℕ := pen p / 4
/-- A value that lies below down on the even places and on the odd places, once they are put in order. -/
def par (j : Fin 512) : ℕ := (121 - j.val) ^ 2 / 4
def coarse (D : Rounded) : ℕ := ∑ i, up (place (D i))
def fine (D : Rounded) : ℕ := ∑ i, down (place (D i))
/-- The chance that n independent values of f add up to at most x. -/
def cdf {Ω : Type} [Fintype Ω] (f : Ω → ℕ) (n x : ℕ) : ℝ := 𝔼 d : Fin n → Ω, ind (∑ i, f (d i) ≤ x)
/-- The chance that a first sum is at most T and a second sum at most the first. -/
def both (T : ℕ) : ℝ := 𝔼 d : Place → Fin 1024, ind (∑ i, up (d i) ≤ T) * cdf par 1536 (∑ i, up (d i))
/-- The chance that h holds, given that one place lies at distance d from the edge of its bucket. -/
def slope (T d : ℕ) : ℝ := cdf up 1535 (T - ((122 - d) ^ 2 + 3) / 4)
/-- The sum of ψ over the values within u of the edge of a bucket, for digits of 511 values. -/
def climb (ψ : ℕ → ℝ) (u : ℝ) : ℝ := ∑ x ∈ range ⌈u⌉₊, ψ (x / 511)
/-- The error of rounding to 14 bits, in units of the value. -/
def err (x : Fq) : ℝ := x.val - q / 2 ^ 14 * ((2 ^ 15 * x.val + q) / (2 * q) : ℕ)

/-! ## The parts -/
/-- Over A and the pads the model's points are uniform, and a win gives a light hint at rank 0. -/
def Modelled : Prop := ∀ (S : Finset Party) (lead : Party) (s : Pair) (c : Challenge) (y : Party → Pair),
  IsLeast (S : Set Party) lead → Spans (∑ j ∈ S, modq (y j).1) (modq s.1) →
  𝔼 m : Model, ind (Wins (S.erase lead) (rest S s c y) c m) ≤
    𝔼 x : Mat × (Party → Point), ind (weight (responseClear S x.1 s y x.2 0 c).h ≤ 55)
/-- The places at one offset are nearly uniform. -/
def Single : Prop := ∀ S k T, (1 - 1536 / q) * cdf up 1536 T ≤ 𝔼 m : Model, ind (coarse (digits S m k) ≤ T)
/-- Two offsets are nearly independent, once the parity of each place of the second is fixed. -/
def Pairs : Prop := ∀ S k k' T, k ≠ k' →
  𝔼 m : Model, ind (coarse (digits S m k) ≤ T ∧ fine (digits S m k') ≤ coarse (digits S m k)) ≤ 1.456 * both T
/-- One coefficient: the values of the least signer's point at which the two high parts differ lie next to the edges of
the 16 buckets. The other terms have the digit n and the value g, and e is the second part less c t0. -/
def Geometry : Prop := ∀ (n g e : ℤ) (φ : Fin 1024 → ℝ) (ψ : ℕ → ℝ), Monotone ψ → (∀ d, 0 ≤ ψ d) →
  (∀ p, φ p ≤ ψ (min p.val (1024 - p.val))) →
  𝔼 v : Fq, (let x : ZMod (2 ^ 14) := ((2 ^ 15 * v.val + q) / (2 * q) : ℕ) + n
    φ (place x) * ind (useHint false (v + g - e) ≠ (((x + 512).val / 1024 : ℕ) : ZMod 16))) ≤
    16 / q * climb ψ (|(e : ℝ) - (g - (q : ℝ) / 2 ^ 14 * n)| + 260)
/-- Over the key t, the mean of that bound lies below a parabola. -/
def Smooth (T : ℕ) (α β : ℝ) : Prop := ∀ (c : Challenge) (i : Place) (x : ℝ), GoodChallenge c →
  𝔼 t : Point, 16 / q * climb (slope T) (|x - scale c (low t) i| + 260) ≤ α + β * x ^ 2
/-- The chance that h holds and coefficient i takes a hint. -/
def Weighted (T : ℕ) (α β : ℝ) : Prop := ∀ S V c k i, GoodChallenge c →
  𝔼 m : Model, ind (coarse (digits S m k) ≤ T ∧ hints S V c m k i) ≤ 1.0001 * (α + β * (V i ^ 2 + (#S + 2) * 65536))

/-! ## The numbers -/
def level : ℕ := 333000
/-- Upper bounds of slope level d, in units of 10 ^ -12. -/
def table : List ℕ := [4677361, 4727055, 4778091, 4827951, 4879161, 4929154, 4980508, 5030602, 5082065, 5132228, 5183768, 5233965,
  5285548, 5335745, 5387336, 5437499, 5489063, 5539156, 5590657, 5640644, 5692046, 5741891, 5793158, 5842823,
  5893918, 5943367, 5994252, 6043448, 6094085, 6142990, 6193342, 6241917, 6291945, 6340153, 6389819, 6437622,
  6486887, 6534246, 6583071, 6629948, 6678295, 6724651, 6772482, 6818278, 6865554, 6910753, 6957434, 7001998,
  7048047, 7091938, 7137317, 7180496, 7225167, 7267598, 7311523, 7353168, 7396310, 7437133, 7479456, 7519421,
  7560887, 7599958, 7640533, 7678675, 7718322, 7755501, 7794186, 7830368, 7868057, 7903209, 7939869, 7973957,
  8009556, 8042550, 8077055, 8108924, 8142305, 8173019, 8205246, 8234776, 8265819, 8294137, 8323969, 8351048,
  8379641, 8405455, 8432784, 8457308, 8483348, 8506559, 8531285, 8553160, 8576551, 8597068, 8619101, 8638241,
  8658897, 8676640, 8695900, 8712228, 8730074, 8744972, 8761388, 8774841, 8789811, 8801805, 8815317, 8825839,
  8837879, 8846920, 8857478, 8865027, 8874093, 8880143, 8887710, 8892253, 8898314, 8901346, 8905896, 8907413,
  8910448, 8910448, 8911965]
def alpha : ℝ := 1.5254 / 10 ^ 7
def beta : ℝ := 2.6861 / 10 ^ 16
def Mass : Prop := 0.0698 ≤ 8192 * cdf up 1536 level
def Both : Prop := both level ≤ 8.28 / 10 ^ 11
def Envelope : Prop := ∀ d ≤ 122, slope level d ≤ table.getD d 0 / 10 ^ 12
def Weighs : Prop := Geometry → Smooth level alpha beta → Weighted level alpha beta
def Smooths : Prop := Envelope → Smooth level alpha beta
end Graupel.Luck.Hint
