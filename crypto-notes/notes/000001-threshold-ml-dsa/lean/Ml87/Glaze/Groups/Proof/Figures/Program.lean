import Ml87.Glaze.Centred.Game.Proof.Figures.Program
import Ml87.Glaze.Centred.Game.Statement.Figures
import Ml87.Glaze.Groups.Proof.Check.Rows
-- A copy of `Ml87.Glaze.Joined.Proof.Figures.Program` for keys on small groups.
/-! # The program that computes the bounds on the lack and on a wrap -/
namespace Glaze.Game.Joined.Qty
open Glaze.Proof.Table Pingo.Scores.Proof Glaze.Game.Qty

/-- A line `(α · 729 u + γ)/3¹⁹` on the interval from `k₀/729` to `k₁/729`. -/
structure Piece where (k₀ k₁ α γ : ℤ)
/-- The largest value of `r x - τ r²/2` for `r` between `l` and `h`. -/
def peakQ (l h τ x : ℚ) : ℚ := if 0 < τ ∧ τ * l ≤ x ∧ x ≤ τ * h then x ^ 2 / (2 * τ) else max (l * x - τ * l ^ 2 / 2) (h * x - τ * h ^ 2 / 2)
/-- The scales `b' ≤ b` of a cheater's inner product, the curvature and a shift. -/
structure Side where (b b' τ c : ℚ)
def loQ (s : ℕ) : ℚ := lowTable.getD s 0 / 1024
def hiQ (s : ℕ) : ℚ := highTable.getD s 0 / 1024
/-- What a line must reach at the knot `k`, on the scale `3¹⁹`. It is never negative. -/
def Side.need (S : Side) (s : ℕ) (k : ℤ) : ℚ :=
  max 0 ((max (peakQ (loQ s) (hiQ s) S.τ (S.b * k / 729)) (peakQ (loQ s) (hiQ s) S.τ (S.b' * k / 729)) + S.c) / S.b * 3 ^ 19)
def Side.knots (S : Side) (s : ℕ) : List ℤ :=
  let at' (r : ℚ) : ℤ := 2 * ⌊S.τ * r / S.b * 729 / 2 + 1 / 2⌋
  [2 * ⌈-S.need s 0 / (loQ s * S.b' / S.b * 3 ^ 13) / 2⌉ + 2, 0] ++ (if S.τ ≤ 0 then [] else if s = 0 ∨ s = 62 then (List.range 6).map fun j : ℕ => at' (loQ s + (hiQ s - loQ s) * j / 5) else [at' ((loQ s + hiQ s) / 2)]) ++ [729]
/-- The chords between the knots. Parities keep the low bits of large numbers apart, by which the kernel's tables tell them. -/
def Side.chords (S : Side) (s : ℕ) : ℤ → List ℤ → List Piece
  | k₀, k₁ :: l => forceI k₁ fun k₁ => forceQ (S.need s k₀) fun y₀ => forceQ (S.need s k₁) fun y₁ => forceI (2 * ⌊(y₁ - y₀) / (k₁ - k₀) / 2⌋) fun α =>
      forceI (2 * ⌈max (y₀ - α * k₀) (y₁ - α * k₁) / 2⌉ + 1) fun γ => ⟨k₀, k₁, α, γ⟩ :: S.chords s k₁ l
  | _, [] => []
def Side.pieces (S : Side) (s : ℕ) : List Piece := S.chords s (-729) (S.knots s)
/-- The pieces follow one another from `a` to 729. -/
def chain : ℤ → List Piece → Bool
  | a, [] => a = 729
  | a, p :: P => p.k₀ = a && p.k₀ ≤ p.k₁ && chain p.k₁ P
def Side.fits (S : Side) (s : ℕ) (p : Piece) : Bool :=
  S.need s p.k₀ ≤ p.α * p.k₀ + p.γ && S.need s p.k₁ ≤ p.α * p.k₁ + p.γ && 0 ≤ p.α && 10 * p.α ≤ 236 * 3 ^ 13 && 0 ≤ p.γ && 2 * p.γ ≤ 7 * 3 ^ 19
def Side.valid (S : Side) : Bool := (List.range 63).all fun s => chain (-729) (S.pieces s) && (S.pieces s).all (S.fits s)

/-- Evaluates a number and passes it on. -/
def keep {α : Type} (k : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f n) (k.add 1)
@[simp] theorem keep_eq {α : Type} (k : ℕ) (f : ℕ → α) : keep k f = f k := rfl
/-- `∫₀ᵗ (1 - x²)ᵖ dx` at `t = k/729`, times `(2p + 1)‼ 729^(2p + 1)`, for `u = 2 · 729²` and `v = 729² - k²`. The state holds this value, `(2p + 1)‼` and `k vᵖ`. -/
def below (u v : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, I, _, _ => I
  | f + 1, p, I, Q, w => keep (w.mul v) fun w => keep ((I.mul (u.mul (p + 1))).add (Q.mul w)) fun I => keep (Q.mul (2 * p + 3)) fun Q =>
      keep (p + 1) fun p => below u v f p I Q w
def upTo (k : ℤ) : ℤ := k.sign * below 1062882 (531441 - k.natAbs ^ 2) 127 0 k.natAbs 1 k.natAbs
/-- The moments of a line on its interval, by their recurrence, added to a list with the weight `w`. The list ends at a division that is not exact. -/
def moments (a c d d' η₀ η₁ w : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _, _, _ => []
  | x :: l, k, m, n, r₀, r₁ => keep (x.add (n.mul w)) fun x => keep (((m.mul (d.mul k)).add (n.mul (c.mul ((k.mul 2).add 256)))).add (r₀.mul a)) fun y =>
      keep ((m.mul (d'.mul k)).add (r₁.mul a)) fun y' => keep ((y.sub y').div (k.add 256)) fun n' =>
      bif ((n'.mul (k.add 256)).add y').beq y then keep (r₀.mul η₀) fun r₀ => keep (r₁.mul η₁) fun r₁ => keep (k.add 1) fun k =>
        x :: moments a c d d' η₀ η₁ w l k n n' r₀ r₁ else []
/-- A common multiple of the numbers up to 530. -/
def common : ℕ := (List.range' 1 530).foldl Nat.lcm 1
def Piece.add (Λ w : ℕ) (p : Piece) (l : List ℕ) : List ℕ :=
  forceN (729 * p.α.toNat) fun a => forceN p.γ.toNat fun c => forceN (a * a - c * c) fun d => forceN (c * c - a * a) fun d' =>
  forceN (p.α * p.k₀ + p.γ).toNat fun η₀ => forceN (p.α * p.k₁ + p.γ).toNat fun η₁ =>
  forceN (Λ * 729 * (upTo p.k₁ - upTo p.k₀).toNat) fun y => forceN (y / Nat.doubleFactorial 255) fun n =>
  forceN (Λ * (531441 - p.k₀.natAbs ^ 2) ^ 128) fun r₀ => forceN (Λ * (531441 - p.k₁.natAbs ^ 2) ^ 128) fun r₁ =>
  if n * Nat.doubleFactorial 255 = y then moments a c d d' η₀ η₁ w l 0 0 n r₀ r₁ else []
def addAll (Λ w : ℕ) : List Piece → List ℕ → List ℕ
  | [], l => l
  | p :: P, l => addAll Λ w P (p.add Λ w l)
/-- The weighted sums of the moments over the shells in a list. -/
def Side.sums (S : Side) (Λ : ℕ) : List ℕ → List ℕ → List ℕ
  | [], l => l
  | s :: t, l => forceL (addAll Λ (if s < 31 then 32 else 1) (S.pieces s) l) fun l => S.sums Λ t l
/-- Divides the sum with the number `k` by its scale. -/
def divide : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | x :: l, k, u, v => forceN (x * u / v) fun y => forceN (u * 9) fun u => forceN (v * (3 ^ 19 * (k + 1))) fun v => forceN (k + 1) fun k => y :: divide l k u v
/-- The coefficients `9ᵏ 3²⁰ E[Yᵏ]/k!` of the transform, rounded down, over the shells from `s` on, `n` of them. -/
def Side.coefs (S : Side) (s n : ℕ) : List ℕ :=
  forceN common fun Λ => divide (S.sums Λ (List.range' s n) (List.replicate 270 0)) 0 (3 ^ 20 * Nat.doubleFactorial 255) (2 ^ 138 * Nat.factorial 127 * 729 ^ 256 * Λ)
/-- The coefficients from the last one down, each on the scale of the last. -/
def scaled (l : List ℕ) : List ℕ := l.reverse.mapIdx fun i c => c * 2187 ^ i
def add₃ (x y z : List ℕ) : List ℕ := List.zipWith (· + ·) x (List.zipWith (· + ·) y z)
/-- An upper bound on the size of the transform at `(a + i b)/243`, on the scale `3¹⁶`. -/
def sizeUp (l : List ℕ) (a b : ℕ) : ℕ := match horner a b l 0 0 0 0 with
  | (x, x', y, y') => forceN ((x - x' + (x' - x)) / 3 ^ 1887 + 1) fun x => forceN ((y - y' + (y' - y)) / 3 ^ 1887 + 1) fun y => rootUp (x * x + y * y) + 12
/-- The value on the real line, rounded down. `realUp` and `realDown` bound the transform there. -/
def value (l : List ℕ) (a : ℕ) : ℕ := (horner a 0 l 0 0 0 0).1 / 3 ^ 1887
/-- The size at `(a + i b)/243`, or the value on the real line where the series is not read. -/
def sizeAt (l : List ℕ) (a b : ℕ) : ℕ := if a ^ 2 + b ^ 2 ≤ 1340 ^ 2 then sizeUp l a b else value l a + 13
def realUp (l : List ℕ) (a : ℕ) : ℚ := mkRat (value l a + 13) (3 ^ 16)
def realDown (l : List ℕ) (a : ℕ) : ℚ := mkRat (value l a - 12) (3 ^ 16)
/-- The values of a part of the shells at two points. -/
def Side.part (S : Side) (s a a' v v' : ℕ) : Bool := forceL (S.coefs s 21) fun l => l.length = 270 && forceL (scaled l) fun l => value l a ≤ v && value l a' ≤ v'

/-- Upper bounds on `e^x` for all `x`, and on the logarithm of the moment generating function of an honest score. -/
def exUp (x : ℚ) : ℚ := if x ≤ 4096 then expUp x else 3 ^ ⌈x⌉.toNat
def logLo (x : ℚ) : ℚ := Check.series x - |x| ^ 9 / (1 - |x|)
def spreadUp (L : Line) (h : ℕ) (s : ℚ) : ℚ := let x := if 0 ≤ s then s * Check.tOf L lnLo else s * Check.tOf L lnHi
  h * ((if 0 ≤ s then s * Check.ctHi L else s * Check.ctLo L) - 257 / 2 * logLo x + s ^ 2 * Check.lenOf L lnHi ^ 2 / (2 * (1 + x)) + (2⁻¹ ^ 28 + 2⁻¹ ^ 70) * (s ^ 2 - s) / 2)
def marginUp (L : Line) (b : ℚ) : ℚ := (L.slack + 12082 * L.m₀) * (lnHi / (3 * 2 ^ 37)) + 23.6 * (2.1 / 10 ^ 5) * b
/-- The factor of the rounding at `z = t b`, and the two constants in the size of the transform of a covering measure with the offset `a`. -/
def smearUp (z : ℚ) : ℚ := ru (exUp (23.6 / 2 ^ 14 * 0.7072 * z) / (1 - 23.6 / 2 ^ 14 * 0.7071 * z))
def factorUp (a b c t : ℚ) : ℚ := ru ((1 + 3.38 / 10 ^ 7) * exUp (t * (a - c)) * smearUp (t * b))
def rareUp (a b t : ℚ) : ℚ := ru (2⁻¹ ^ 169 * exUp (t * (a + (23.6 * (1 + 2⁻¹ ^ 16) * b + 0.18))) * smearUp (t * b))
def coverUp (a b c t v : ℚ) : ℚ := ru (factorUp a b c t * v + rareUp (a - c) b t)
def teeth (L : Line) : List ℕ := if L.comb = 64 then shortComb else combIntegers
def lowUp (L : Line) (t : ℚ) : ℚ :=
  forceQ (expUp ((1 - t) * lnLo)) fun r => ru (((teeth L).map fun n : ℕ => exUp (t * (n * lnHi / (3 * 2 ^ 37)))).sum / (teeth L).length * (r / (2 * (1 - r))))
/-- The choices for one row: the two sides, the points `a/243` of the line, of the terms `K ≥ n` and of the two tails, and `E` for the centre of the tilted distribution. -/
structure Choice where (up down : Side) (a a₁ a₂ a₃ : ℕ) (E : ℚ)
/-- The check of one row, with the table `l` and the sizes for the upper side and the values `v₁` and `v₃` for the lower one. -/
def rowWith (L : Line) (X : Choice) (l sizes : List ℕ) (v₁ v₃ : ℚ) : Bool := forceL l fun l =>
  let b := X.up.b; let tHi := Check.tOf L lnHi; let Λ : ℚ := L.level / 1000
  forceQ (X.a / 243 / b) fun t => forceQ (X.a₁ / 243 / b) fun lam => forceQ (X.a₂ / 243 / b) fun s => forceQ (X.a₃ / 243 / b) fun s' =>
  forceQ (ru (L.follow.C * (lnHi / (3 * 2 ^ 37)) + marginUp L b)) fun p => forceQ (ru (-(L.follow.C * (lnLo / (3 * 2 ^ 37))) + marginUp L b)) fun p' =>
  forceQ (ru ((realUp l (X.a + 60) / X.E + X.E * realUp l (X.a - 60) - 2 * realDown l X.a) / 1800)) fun bend =>
  forceQ (factorUp p b X.up.c t) fun α => forceQ (rareUp (p - X.up.c) b t) fun e => forceQ (lowUp L t) fun low => forceQ (coverUp p b X.up.c t (realUp l X.a)) fun m =>
  forceN ⌈243 * b⌉.toNat fun a₀ => forceQ (coverUp p b X.up.c 1 (realUp l a₀)) fun one => forceQ (coverUp p b X.up.c s (realUp l X.a₂)) fun far =>
  forceQ (coverUp p' b X.down.c lam v₁) fun deep => forceQ (coverUp p' b X.down.c s' v₃) fun far' =>
  forceQ (Check.lenOf L lnLo ^ 2 / (b ^ 2 * ((1 + t * tHi) * ((1 + t * tHi) ^ 2 + (12 / b * tHi) ^ 2))) - 1 / 10 ^ 9) fun η₀ => forceQ (mkRat ⌊η₀ * 3 ^ 20⌋ (3 ^ 20)) fun η₁ =>
  decide (X.down.b = b ∧ X.down.b' = X.up.b' ∧ 4101 / 4096 * Check.lenOf L lnHi ≤ b ∧ b ≤ 0.0825 ∧ X.up.b' ≤ 4084.9 / 4096 * ((L.follow.b - 2) * (L.m₀ * lnLo / (6 * 2 ^ 21))) ∧
    X.up.τ ≤ Check.tOf L lnLo ∧ X.down.τ ≤ -tHi ∧ X.up.c ≤ 0.18 ∧ X.down.c ≤ 0 ∧ 60 ≤ X.a ∧ X.a ≤ 1200 ∧ 0 < X.E ∧ 2 < t ∧ t ≤ 200 ∧ lam ≤ 100 ∧ 1 ≤ s ∧ s ≤ 100 ∧ s' ≤ 100 ∧ a₀ ≤ 870 ∧ 1 ≤ realUp l a₀ ∧
    X.a₁ ≤ 1200 ∧ X.a₂ ≤ 1200 ∧ X.a₃ ≤ 1200 ∧ 0 < η₁ ∧ η₁ ≤ η₀) && (List.range' L.fewest (L.m + 1 - L.fewest)).all fun h =>
    let n := L.T' - h; let η := h * η₁
    forceQ (cellSum (ru (1 - η * (8 / 59049) + (η * (8 / 59049)) ^ 2 / 2)) (sizes.map fun r => ru ((α * (mkRat r (3 ^ 16) + bend) + e) ^ n)) 1 1 0) fun sum =>
    decide ((1 + 2⁻¹ ^ 150) * (exUp (spreadUp L h t - t * (Λ - 1 / 10 ^ 10)) * low / t / 3.141592 *
          ((sum * (2 / 729) + m ^ n * expUp (-8 * η) / (4 * η)) / b + exUp (-72 * η) * m ^ n * 20536) +
        2.35 * 2⁻¹ ^ 78 * h * exUp (-Λ) * one ^ n + 2⁻¹ ^ L.chain * exUp (lam * (Λ + 3.5 - L.chain * lnLo + 1 / 10 ^ 10) + spreadUp L h (-lam)) * deep ^ n) ≤ 0.305 / 2 ^ 72 ∧
      1.001 * (exUp (-(s * 11.4) + spreadUp L h s) * far ^ n + exUp (-(s' * 12) + spreadUp L h (-s')) * far' ^ n) ≤ 2⁻¹ ^ 191)

end Glaze.Game.Joined.Qty
