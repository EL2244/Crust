import Model.Iface
/-! The lighter layer: blocks of 32 nonces in two parts, censored noise, the test on two challenges. -/
namespace Lighter
open Skel Sig Lean.Grind E2E

/-- The prime 1944 q + 1, the steps g and S of the noise, and the grid of the tables. -/
scoped notation "𝐩" => (16291530649 : Int)
scoped notation "𝐩ₙ" => (16291530649 : Nat)
scoped notation "𝐠" => (134217728 : Nat)
scoped notation "𝐒" => (8388608 : Nat)
scoped notation "𝐔" => (1125899906842624 : Nat)

/-- One part of the nonce: m polynomials, divisor G, share al of rounding noise, weights, and the mixing matrix, the product of the
matrix with the rows core (bit 1 is −1) and the Sylvester matrix of order 2^lw. -/
structure Part where
  (m G den lw : Nat)
  al : Rat
  a : List Int
  rows : List (List Int)
  core : List Nat
namespace Part
variable (p : Part)
def d : Nat := 256 * p.m
def n : Nat := 32 * p.d
def mix (i j : Nat) : Int := Had.pm (p.core.getD (i / 2 ^ p.lw) 0) (j / 2 ^ p.lw) * Had.sgnN 16 (i % 2 ^ p.lw &&& j % 2 ^ p.lw)
def signs : Nat := p.a.length + p.rows.length
/-- Line 1: an entry on its signs. -/
def entry (b : Nat → Bool) : Int := sumTo p.a.length (fun i => sgn (b i) *
  (p.a.getD i 0 + sumTo p.rows.length fun e => (p.rows.getD e []).getD i 0 * sgn (b (p.a.length + e)))) / p.den
def entryLaw : Dist Int := (draws fairBit false p.signs).map p.entry
def mixed (o z : Nat → Int) (i : Nat) : Int := o i * sumTo p.n fun j => p.mix i j * z j
/-- Line 2. -/
def law : Dist (Nat → Int) := (draws p.entryLaw 0 p.n).bind fun z => (draws (fairBit.map sgn) 0 p.n).map fun o => p.mixed o z
end Part

/-- A parameter set of ML-DSA with its tests: hc bytes of c~, nV rows of the conversion. -/
structure Level where
  (k l eta tau gamma1 gamma2 hc nV : Nat)
  (cap0 cap1 cap0' cap1' capc capp : Int)
/-- A row of the table of parameters. F and A are the cut points of the two tables in units of 2^-50. -/
structure Row extends Level where
  (p1 p2 : Part)
  L : Rat
  (wlo whi : Int)
  (F A : List Nat)

namespace Level
variable (Λ : Level)
def d1 : Nat := 256 * Λ.l
def d2 : Nat := 256 * Λ.k
def d : Nat := Λ.d1 + Λ.d2
def Short (s : Nat → Int) : Prop := ∀ n, n < Λ.d → -(Λ.eta : Int) ≤ s n ∧ s n ≤ Λ.eta
def auto (c : NP Int) : NP Int := c * c.conj
/-- τ coefficients ±1, and the challenge test. -/
def Passes (c : NP Int) : Prop := IsChallenge Λ.tau c ∧ sum127 (auto c) (auto c) ≤ Λ.capc
/-- The pair test, squared. -/
def Pairs (c c' : NP Int) : Prop :=
  let x := auto (c + c'); let r := Λ.capp - x.coeff 0 * Λ.cap0
  0 ≤ r ∧ 4 * Λ.cap1 * sum127 x x ≤ r * r
def Good (c : NP Int × NP Int) : Prop := Λ.Passes c.1 ∧ Λ.Passes c.2 ∧ Λ.Pairs c.1 c.2
end Level

/-- The last weight and the length of a chain whose squared weights sum to sq or more. -/
def rule (sq : Nat) : Nat × Nat :=
  let n0 := ((List.range 21).filter fun n => sqSum n ≤ sq).foldl max 0
  let rest := sq - sqSum n0
  (n0, (bisect (2 ^ ruleSh rest) rest 11 0 + 1) * 2 ^ ruleSh rest)
/-- The number of cut points above u. -/
def above (l : List Nat) (u : Nat) : Nat := (l.filter (u < ·)).length
def roundTo (N : Int) : Int := (2 * N + 𝐩) / (2 * 𝐩)

namespace Row
variable (R : Row)
/-- The part of the coefficient at place n of a nonce. -/
def part (n : Nat) : Part := if n < R.d1 then R.p1 else R.p2
def lam (n : Nat) : Int := 1944 / (R.part n).G
/-- Γ, and the norm bounds of the key test. -/
def Gam (s : Nat → Int) : NP Int := sumTo (R.l + R.k) fun i => NP.C (((R.part (256 * i)).G / 2 : Nat) : Int) * Level.auto (polys s i)
def Gam1 (s : Nat → Int) : NP Int := sumTo R.l fun i => Level.auto (polys s i)
def KeyTest (s : Nat → Int) : Prop := (R.Gam s).coeff 0 ≤ R.cap0 ∧ sum127 (R.Gam s) (R.Gam s) ≤ R.cap1 ∧
  (R.Gam1 s).coeff 0 ≤ R.cap0' ∧ sum127 (R.Gam1 s) (R.Gam1 s) ≤ R.cap1'
/-- The integer exponent t. -/
def expo (s x : Nat → Int) (c : NP Int) : Int :=
  -NP.ip c (sumTo (R.l + R.k) fun i => polys x i * (polys s i).conj) - NP.ip (Level.auto c) (R.Gam s)
/-- A block, and its nonce a. -/
def blockLaw : Dist ((Nat → Int) × (Nat → Int)) := R.p1.law.bind fun x => R.p2.law.map fun y => (x, y)
def nonce (x : (Nat → Int) × (Nat → Int)) (a n : Nat) : Int :=
  if n < R.d1 then x.1 (R.d1 * a + n) else if n < R.d then x.2 (R.d2 * a + (n - R.d1)) else 0

/-- Line 5: S A and three uniform terms. -/
def fine : Dist Nat := (unifNat 𝐔).bind fun u => (draws (unifNat 𝐒) 0 3).map fun v => 𝐒 * (15 - above R.A u) + sumTo 3 v
/-- Lines 4 and 5: E_j less the lower end, none if not live. -/
def level (u e : Nat) : Option Nat := if above R.F u = 0 then none else some (𝐠 * (above R.F u - 1) + e)
def noiseLaw : Dist (Option Nat × Option Nat) :=
  (unifNat 𝐔).bind fun u => R.fine.bind fun e => R.fine.map fun e' => (R.level u e, R.level (𝐔 - 1 - u) e')
/-- The opened scalar v admits the interval of the mask r. -/
def Admits (v r : Int) : Prop :=
  let lo := r / 𝐠 * 𝐠; let up := (v - lo) % 𝐩; let dn := (v - min (lo + 𝐠) 𝐩 + 1) % 𝐩
  R.wlo ≤ dn ∧ dn ≤ up ∧ up < R.whi
instance (v r : Int) : Decidable (R.Admits v r) := by unfold Admits; infer_instance
/-- The bit b for the exponent t, when v is opened: the mask is v − t − e. -/
def bit (t : Int) (e : Option Nat) (v : Nat) : Bool := e.any fun e => decide (R.Admits v ((v - t - e) % 𝐩))
/-- Line 9: false is challenge 1, true is challenge 2. -/
def pick (b b' : Bool) : Option Bool := if b = b' then none else some b'

/-- The noise of one rounding party at place n, and the sum over f + 1 parties. -/
def sq (f n : Nat) : Nat := ((R.part n).al * R.L * 𝐩ₙ ^ 2 / (17424 / 100 * (R.part n).G * (f + 1 : Nat))).ceil.toNat
def dither (f n : Nat) : Dist Int :=
  (draws gaussLaw 0 ((rule (R.sq f n)).1 + 1)).map (chainVal (rule (R.sq f n)).1 (rule (R.sq f n)).2)
def eLaw (f : Nat) : Dist (Nat → Int) :=
  prodF (fun n => (draws (R.dither f n) 0 (f + 1)).map (sumTo (f + 1))) (fun _ => 0) (List.range R.d)

/-- The opened scalars, and the challenge that is answered with its integer vector. -/
abbrev Out := (Nat × Nat) × Option (Bool × (Nat → Int))
def shift (s : Nat → Int) (c : NP Int) (n : Nat) : Int := (c * polys s (n / 256)).coeff (n % 256)
/-- One attempt of Rej. -/
def rej1 (s : Nat → Int) (f : Nat) (c : NP Int × NP Int) (x : Nat → Int) : Dist Out :=
  R.noiseLaw.bind fun e => (unifNat 𝐩ₙ).bind fun v => (unifNat 𝐩ₙ).bind fun v' => (R.eLaw f).map fun z =>
    ((v, v'), (pick (R.bit (R.expo s x c.1) e.1 v) (R.bit (R.expo s x c.2) e.2 v')).map fun j =>
      (j, fun n => if n < R.d then 𝐪 * R.lam n * x n + 𝐩 * shift s (if j then c.2 else c.1) n + z n else 0))
def rej (s : Nat → Int) (f : Nat) (c : Nat → NP Int × NP Int) : Dist (Nat → Out) :=
  R.blockLaw.bind fun x => prodF (fun a => R.rej1 s f (c a) (R.nonce x a)) (fun _ => ((0, 0), none)) (List.range 32)
/-- **The bound for one block**, at order b + 1, for all keys and pairs. An attempt without a pair has the pair (0, 0). -/
def Block (b : Nat) (δ ρ : Rat) (sim : Nat → Dist (Nat → Out)) : Prop :=
  ∀ s, R.Short s → R.KeyTest s → ∀ f, 1 ≤ f → f ≤ 63 → ∀ c : Nat → NP Int × NP Int, (∀ a, a < 32 → R.Good (c a) ∨ c a = (0, 0)) →
    ∃ cut, Close δ (R.rej s f c) cut ∧ RenyiLe b cut (sim f) ρ
end Row
end Lighter
