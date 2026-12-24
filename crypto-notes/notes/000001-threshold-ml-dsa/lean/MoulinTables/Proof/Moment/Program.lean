import MoulinTables.Proof.Moment.Lists

/-! # The program that bounds the cost on cells

Values are integers in the unit `2^-320`, places in the unit `2^-14` and sums of costs in the unit `2^-200`. On each wide cell the smoothed table is
a polynomial of degree 11 in `η ∈ [-1, 1]`, up to a known error. Each narrow cell reads this polynomial. -/
namespace MoulinTables.Moment

def force {α : Type} (x : Nat) (k : Nat → α) : α := match x with | 0 => k 0 | n + 1 => k (n + 1)
def forceI {α : Type} (x : Int) (k : Int → α) : α :=
  match x with | .ofNat n => force n fun n => k (.ofNat n) | .negSucc n => force n fun n => k (.negSucc n)
def forceL {α : Type} : List Int → (List Int → α) → α
  | [], k => k []
  | a :: l, k => forceI a fun a => forceL l fun l => k (a :: l)
def forceN {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | a :: l, k => force a fun a => forceN l fun l => k (a :: l)
def one : Nat := 2 ^ 320

/-! ## Exponentials -/
def series (e z : Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => force (one + ((s * z) >>> 320) / (k + 1) + e * 2) fun s => series e z k s
def squares (e p : Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => force ((s * s) >>> p + e) fun s => squares e p k s
def expLo (a b : Nat) : Nat := force (a * 2 ^ 300 / b) fun z => squares 0 320 20 (series 0 z 10 one)
def expHi (a b : Nat) : Nat := force (a * 2 ^ 300 / b + 1) fun z => squares 1 320 20 (series 1 z 11 (2 * one))
/-- Bounds on the exponential of `(p - n)/d`. The upper one needs `Fits`. -/
def fits (p n d : Nat) : Bool := decide (p ≤ n + d * 2 ^ 19)
def upper (p n d : Nat) : Nat := if p ≤ n then one * one / max (expLo (n - p) d) 1 + 1 else expHi (p - n) d
def lower (p n d : Nat) : Nat := if n ≤ p then expLo (p - n) d else if fits n p d then one * one / expHi (n - p) d else 0

/-! ## Polynomials -/
def addPow (X : Int) : Int → List Int → List Int
  | _, [] => []
  | t, a :: l => forceI (a + t) fun s => forceI (t * X) fun t => s :: addPow X t l
def scaleDown (gn gd : Nat) : Nat → Nat → Nat → List Int → List Int
  | _, _, _, [] => []
  | num, den, k, a :: l => force (num * gn) fun num' => force (den * gd * (k + 1)) fun den' => (a * num / den) :: scaleDown gn gd num' den' (k + 1) l
def addP : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q
def mulP : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => forceL (addP (q.map (a * ·)) (0 :: mulP p q)) id
def absSum : List Int → Nat | [] => 0 | a :: l => force (absSum l) fun s => a.natAbs + s
def lip₁ : List Int → Nat | [] => 0 | _ :: l => force (lip₁ l) fun s => absSum l + s
def lip₂ : List Int → Nat | [] => 0 | _ :: l => force (lip₂ l) fun s => lip₁ l + s
def widen : List Int → List Int | [] => [] | a :: l => (a * (1024 ^ l.length : Nat)) :: widen l
def horner (e : Int) : List Int → Int | [] => 0 | a :: l => forceI (horner e l) fun r => a + e * r

/-- A range of shifts from `n₀/d` to `n₁/d`, with a centre and a radius in the unit of places. -/
structure Span where (n₀ n₁ d mid rad : Nat)
/-- A table with `a₁ = 1/2v`, `a₂ = 1/2τ` and the factor `c` of the envelope, the width of a wide cell, its part left of the centre and the spacing of the grid. -/
structure Setup where (masses : List Nat) (bits a₁n a₁d a₂n a₂d cn cd wide left gap : Nat) (spans : List Span)

/-- The truncated series of `exp(-κ η²)`, times `120 kd⁵`. -/
def bell (kn kd : Int) : List Int := [120 * kd ^ 5, 0, -120 * kn * kd ^ 4, 0, 60 * kn ^ 2 * kd ^ 3, 0, -20 * kn ^ 3 * kd ^ 2, 0, 5 * kn ^ 4 * kd, 0, -kn ^ 5]
def phiHi (X : Int) : Nat := forceI (if X.natAbs < 2 ^ 108 then 2 ^ 108 else X) fun X =>
  force (squares 1 128 8 (2 ^ 128 + X).toNat) fun y => ((y - 2 ^ 128 - 256 * X) * 2 ^ 128 / (X * X) + 1 : Int).toNat

namespace Setup
variable (S : Setup)
def last : Nat := S.masses.length - 1
/-- Bounds on the weight of the value `i - last` at the centre `j`, where `X` is their distance in places. -/
def weight (i : Nat) (X out : Nat) (k : Nat → Nat → Bool) : Bool :=
  force ((i - S.last) + (S.last - i)) fun x => force (S.masses.getD x 0 * if x = 0 then 2 else 1) fun M =>
  force (S.a₁n * S.a₂d * (x * x) * 2 ^ 28) fun p => force (S.a₂n * S.a₁d * (X * X)) fun n => force (S.a₁d * S.a₂d * 2 ^ 28) fun d =>
  if p ≤ n ∧ S.a₂n * (out * out) + 70 * S.a₂d * 2 ^ 28 < S.a₂n * (X * X) then
    force ((M * one) >>> (S.bits + 1 + (n - p) * 144 / (100 * d)) + 1) fun hi => k 0 (hi + hi >>> 200 + 1)
  else fits p n d && force ((M * lower p n d) >>> (S.bits + 1)) fun lo => force ((M * upper p n d) >>> (S.bits + 1) + 1) fun hi =>
    k (lo - (lo >>> 200 + 1)) (hi + hi >>> 200 + 1)
/-- The moments of the weights around the centre `j`, with the errors of weights and series. -/
def moments (j : Int) (out : Nat) : Nat → List Int → Nat → (List Int → Nat → Bool) → Bool
  | 0, mu, e, k => k mu e
  | i + 1, mu, e, k => forceI ((i - S.last : Int) * 2 ^ 14 - j) fun X => force X.natAbs fun Y =>
    decide (S.a₂n * Y ≤ 6 * (S.a₂d * 2 ^ 17)) && S.weight i Y out fun lo hi => force lo fun lo => force hi fun hi =>
      forceL (if lo = 0 then mu else addPow X lo mu) fun mu =>
      force (e + (hi - lo) * 1024 + (2 * lo * (S.a₂n * Y) ^ 12 / ((S.a₂d * 2 ^ 17) ^ 12 * 479001600) + 1)) fun e => moments j out i mu e k
/-- The polynomial at the centre `j`, and its error. -/
def model (j : Int) (k : List Int → Nat → Bool) : Bool :=
  force (j.natAbs - S.last * 2 ^ 14) fun out => S.moments j out (2 * S.last + 1) (List.replicate 12 0) 12 fun mu e =>
  forceL (scaleDown S.a₂n (S.a₂d * 2 ^ 17) 1 1 0 mu) fun s => force (120 * (S.a₂d * 256) ^ 5) fun den =>
  forceL ((mulP s (bell S.a₂n (S.a₂d * 256))).map (· / den)) fun a =>
  force (e + (2 * absSum s * S.a₂n ^ 6 / ((S.a₂d * 256) ^ 6 * 720) + 1) + a.length + absSum (a.drop 12)) fun E => k (a.take 12) E
end Setup

/-- The cost of a narrow cell of width `w` for one range of shifts. -/
def price (A : List Int) (E L₂ u w env lo hi : Nat) (x px : Int) (s : Span) : Nat :=
  forceI ((horner (x - s.mid) A - px) * 2 ^ 14 / (1024 ^ 11 * s.mid : Nat)) fun N =>
  force (16 * L₂ * (2 * u + s.rad) / 1024 + 2 * E * s.d / s.n₀ + 3) fun err => forceI (N + err) fun Nh =>
  forceI (if 0 ≤ Nh then s.n₁ * Nh * 2 ^ 128 / (s.d * lo : Nat) + 1 else -(s.n₀ * -Nh * 2 ^ 128 / (s.d * hi : Nat))) fun X =>
  force (N.natAbs + err) fun M => w * env * (M * M) * phiHi X / (lo * 2 ^ 454) + 1
def prices (A : List Int) (E L₂ u w env lo hi : Nat) (x px : Int) : List Span → List Nat → List Nat
  | s :: l, a :: acc => (a + price A E L₂ u w env lo hi x px s) :: prices A E L₂ u w env lo hi x px l acc
  | _, _ => []
/-- `n` narrow cells from the one with the centre `x` on. -/
def narrow (spans : List Span) (A : List Int) (E L₁ L₂ u w ratio : Nat) : Nat → Int → Nat → List Nat → (List Nat → Bool) → Bool
  | 0, _, _, acc, k => k acc
  | n + 1, x, env, acc, k => forceI (horner x A) fun px => forceI (px / (1024 ^ 11 : Nat)) fun r => force (L₁ * u / 1024 + E + 2) fun d =>
    decide (d < r) && force (r - d).toNat fun lo => force (r + d).toNat fun hi =>
      forceN (prices A E L₂ u w env lo hi x px spans acc) fun acc => forceI (x + w) fun x => force ((env * ratio) >>> 320 + 1) fun env =>
        narrow spans A E L₁ L₂ u w ratio n x env acc k
namespace Setup
variable (S : Setup)
/-- The exponent `-c y/2^28`, as a difference. -/
def envelope (y : Int) (k : Nat → Bool) : Bool :=
  force (S.cn * (-y).toNat) fun p => force (S.cn * y.toNat) fun n => force (S.cd * 2 ^ 28) fun d => fits p n d && force (upper p n d) k
/-- The wide cell from `t` on, in narrow cells of width `2 v`. -/
def cell (v : Nat) (t : Int) (acc : List Nat) (k : List Nat → Bool) : Bool :=
  forceI (t + S.left) fun j => S.model j fun a E => force (lip₁ a) fun L₁ => force (lip₂ a) fun L₂ => forceL (widen a) fun A =>
  S.envelope (j * j + 2 * j * if 0 ≤ j then -(S.left : Int) - S.gap else -(S.left : Int) + 2 * v) fun env => S.envelope (2 * j * (2 * v)) fun ratio =>
  narrow S.spans A E L₁ L₂ (v + S.gap) (2 * v) ratio (S.wide / (2 * v)) (-(S.left : Int) + v) env acc k
def below : List Nat → List Nat → Bool
  | a :: l, b :: m => decide (a ≤ b) && below l m
  | _, _ => true
/-- `n` wide cells from `t` on, whose costs total at most `T` with `acc`. -/
def run (v : Nat) (T : List Nat) : Nat → Int → List Nat → Bool
  | 0, _, acc => below acc T
  | n + 1, t, acc => S.cell v t acc fun acc => forceI (t + S.wide) fun t => run v T n t acc
end Setup

/-! ## The four setups -/
def setupWA : Setup := ⟨wideA, 51, 3, 16, 79, 208, 237, 640, 1920, 920, 1, [⟨32768, 6422528, 1081073793, 49, 49⟩]⟩
def setupNA : Setup := ⟨narrowA, 63, 1, 16, 97, 272, 97, 1280, 1408, 436, 3, [⟨65536, 5898240, 360357931, 136, 134⟩,
  ⟨5898240, 9830400, 360357931, 358, 90⟩, ⟨9830400, 11796480, 360357931, 492, 46⟩, ⟨11796480, 12845056, 360357931, 560, 25⟩]⟩
def setupWB : Setup := ⟨wideB, 50, 15, 68, 805, 2108, 2415, 4624, 1920, 920, 1, [⟨8192, 1605632, 276553761, 48, 48⟩]⟩
def setupNB : Setup := ⟨narrowB, 63, 5, 68, 1065, 2924, 213, 2312, 1408, 436, 3, [⟨16384, 1638400, 92184587, 147, 145⟩,
  ⟨1638400, 3211264, 92184587, 431, 140⟩]⟩

end MoulinTables.Moment
