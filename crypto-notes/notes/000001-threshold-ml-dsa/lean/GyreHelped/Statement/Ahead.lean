import GyreHelped.Statement.Attempt
/-! # Ahead: what opens before the message

This file states the property Ahead of the circuit of helped Gyre: all that the circuit opens before the message is
independent of the attempt's hidden values `(ξ, m, m', u)`, so these may be drawn when the message comes, as the attempt of
`GyreHelped.Statement.Attempt` and the games built on it do. It also states the step Rounding, which ties the circuit's digits to the model's.

The circuit is written for one lane and honest helpers. In the packed circuit every opened value is masked by a uniform
polynomial of full degree that is zero at the lanes, so it shows only its values at the lanes, which are the openings of
this file, one lane at a time. A *kept* value is opened less a fresh uniform mask and shared again; such openings are
uniform and independent of all else, and are left out here. The design voids a lane in which a random value is zero; here
the coins are drawn nonzero, which is the law of a lane that is not void. The batch check and the errors of corrupt helpers
are step 2 of the proof in `proofs/gyre-helped.md`: here every opening reaches the helpers unaltered, and the engine's own claims
(`GyreHelped.Engine`, proved with static corruption and ideal links) treat a coordinator that alters them. The circuit opens four kinds of values.
* A *bit* draws a uniform nonzero `a` and opens `a²`. A root `β` of `a²` is named (the design fixes it: each helper
  computes it from the opened square), and the bit is `1` if `a = β`.
* A *trit* draws a uniform nonzero `a` and opens `a³`. A cube root `s` is named (fixed in the design), and the trit in `{-1, 0, 1}` is
  read from `a/s`, one of the three cube roots of one.
* A *range test* on 23 bits opens `t² (296 + S)(941781 + S')` for a uniform nonzero `t`, where `S` counts the ones among bits
  13 to 22 and `S'` adds the zeros among bits 0 to 12. It is a non-square exactly when the bits' value is below `q`
  (`Range`). A lane draws 1,292 candidates for `ξ` and 1,550 for `R`, and keeps 1,280 and 1,536 that pass, by a fixed rule
  that reads the verdicts alone; the openings of all candidates show.
* A *character test* on a form `φ ≠ 0` draws a bit `(a₀, β₀)` and a uniform nonzero `τ`, and opens `φ τ² (2 a₀ + 3 β₀)`. Since
  5 is a non-square, this opening and the bit give the helpers a shared bit `[φ is a square]`, which nobody opens.
The lane makes `m = U[-4,4] + 9 U[-32,31]` from two trits and six bits, `m' = U[-4,4] + 9 U[0,1] - 5` from two trits and a bit,
and `u` from four bits. It opens `D = x - R`, and runs three character tests on forms of `R`'s bits, `u`'s bits and `D`: two
for `wrap` and one for the borrow. The forms come from the design's tables (`GyreHelped.Engine.Circuit.tables` proves that they
decide `wrap` and the borrow and never vanish); Ahead holds for any forms that never vanish, so this file takes them as a parameter. The
roots may be any true roots named from the place and all opened squares and cubes of the lane; the design fixes them
(each helper computes them from the opened square or cube), which is one case. Roots that also read the range products,
`D` or earlier tests are not covered. -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common
open scoped BigOperators

/-- A uniform nonzero element of `ℤ/q`. -/
def nonzero : PMF Fq := given (unif Fq) (· ≠ 0)
/-- The places of the bits of one lane: the 23 bits of each candidate for `ξ` and for `R`, the four bits of `u`, the six bits of
`m`, the bit of `m'`, and the bit of each character test. -/
inductive BitPlace
  | xi (i : Fin 1292) (b : Fin 23) | r (k : Fin 1550) (b : Fin 23) | u (k : Fin (6 * 256)) (b : Fin 4)
  | m (i : Fin (5 * 256)) (b : Fin 6) | m' (k : Fin (6 * 256)) | test (k : Fin (6 * 256)) (j : Fin 3)
  deriving DecidableEq, Fintype
/-- The places of the trits of one lane: two for each coefficient of `m` and of `m'`. -/
inductive TritPlace
  | m (i : Fin (5 * 256)) (j : Fin 2) | m' (k : Fin (6 * 256)) (j : Fin 2)
  deriving DecidableEq, Fintype
/-- All opened squares and cubes of a lane. -/
abbrev Powers := (BitPlace → Fq) × (TritPlace → Fq)
/-- The roots that are named at each place, from all opened squares and cubes (the design fixes them). -/
structure Roots where (sq : Powers → BitPlace → Fq) (cube : Powers → TritPlace → Fq)
/-- The named roots are roots of the opened values. -/
def Roots.Good (ρ : Roots) : Prop :=
  (∀ pw p, pw.1 p ≠ 0 → IsSquare (pw.1 p) → ρ.sq pw p ^ 2 = pw.1 p) ∧
  (∀ pw p, pw.2 p ≠ 0 → (∃ y : Fq, y ^ 3 = pw.2 p) → ρ.cube pw p ^ 3 = pw.2 p)
/-- The value of a list of bits, the first the lowest. -/
def value {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ i, if b i then 2 ^ (i : ℕ) else 0
/-- The range test's opened product for 23 bits and a coin `t`. -/
def rangeProduct (b : Fin 23 → Bool) (t : Fq) : Fq :=
  t ^ 2 * (296 + (#{i : Fin 23 | 13 ≤ i.val ∧ b i} : ℕ)) *
    (941781 + (#{i : Fin 23 | 13 ≤ i.val ∧ b i} + #{i : Fin 23 | i.val < 13 ∧ b i = false} : ℕ))
/-- A rule that keeps `n` of `c` candidates from their verdicts: it names them, or gives up (the lane is void). -/
abbrev Pick (c n : ℕ) := (Fin c → Bool) → Option (Fin n → Fin c)
/-- The rule keeps distinct candidates that passed. -/
def Pick.Good {c n : ℕ} (pick : Pick c n) : Prop :=
  ∀ pass f, pick pass = some f → Injective f ∧ ∀ i, pass (f i) = true
/-- All that one lane opens before the message: the squares and cubes, the range products of all candidates, `D`, and the
opened values of the character tests. -/
structure Opened where
  (powers : Powers) (xi : Fin 1292 → Fq) (r : Fin 1550 → Fq) (d : Vec 6 Fq) (tests : Vec 6 (Fin 3 → Fq))
/-- One lane, for the roots `ρ`, a cube root of one `ω`, the matrix `A`, the rules that keep candidates, and the forms of the
character tests, which read the bits of a coefficient of `R`, the bits of `u` there and `D` there. It gives the openings, the
hidden values `(ξ, (m, -m'), u)`, and whether the lane is not void. -/
def lane (ρ : Roots) (ω : Fq) (A : Mat) (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256))
    (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) :
    PMF (Opened × (Vec 5 Fq × Pair × Vec 6 (ZMod 16)) × Bool) := do
  let a ← unif (BitPlace → Fqˣ); let a3 ← unif (TritPlace → Fqˣ)
  let tx ← unif (Fin 1292 → Fqˣ); let tr ← unif (Fin 1550 → Fqˣ); let τ ← unif (Vec 6 (Fin 3 → Fqˣ))
  let pw : Powers := (fun p => (a p : Fq) ^ 2, fun p => (a3 p : Fq) ^ 3)
  let bit (p : BitPlace) : Bool := decide ((a p : Fq) = ρ.sq pw p)
  let trit (p : TritPlace) : ℤ :=
    if (a3 p : Fq) = ρ.cube pw p then 0 else if (a3 p : Fq) = ω * ρ.cube pw p then 1 else -1
  let bx (i : Fin 1292) : Fin 23 → Bool := fun b => bit (.xi i b)
  let br (k : Fin 1550) : Fin 23 → Bool := fun b => bit (.r k b)
  match pickX (fun i => decide (value (bx i) < q)), pickR (fun k => decide (value (br k) < q)) with
  | some f, some g =>
    let xi : Vec 5 Fq := fun i => (value (bx (f i)) : Fq)
    let m : Vec 5 ℤ := fun i => trit (.m i 0) + 3 * trit (.m i 1) + 9 * ((value fun b => bit (.m i b) : ℕ) - 32)
    let m' : Vec 6 ℤ := fun k => trit (.m' k 0) + 3 * trit (.m' k 1) + 9 * (if bit (.m' k) then 1 else 0) - 5
    let ub (k : Fin (6 * 256)) : Fin 4 → Bool := fun b => bit (.u k b)
    let u : Vec 6 (ZMod 16) := fun k => (value (ub k) : ℕ)
    let d : Vec 6 Fq := scaled A xi (image A (m, -m')) u - fun k => (value (br (g k)) : Fq)
    let tests : Vec 6 (Fin 3 → Fq) := fun k j =>
      let β := ρ.sq pw (.test k j)
      forms (br (g k)) (ub k) (d k) j * (τ k j : Fq) ^ 2 * (2 * (if bit (.test k j) then β else -β) + 3 * β)
    pure (⟨pw, fun i => rangeProduct (bx i) (tx i), fun k => rangeProduct (br k) (tr k), d, tests⟩, (xi, (m, -m'), u), true)
  | _, _ => pure (⟨pw, fun i => rangeProduct (bx i) (tx i), fun k => rangeProduct (br k) (tr k), 0, 0⟩, (0, 0, 0), false)

/-- **Ahead.** Given that the lane is not void, its openings are independent of its hidden values, which are `ξ` uniform,
`(m, -m')` with the law `maskKey`, and `u` uniform: the law of the two is the product of their laws. This holds for every
matrix, all true roots named from the opened squares and cubes, a cube root of one `ω ≠ 1`, all rules that
keep distinct candidates that passed and succeed when every candidate passes (so that the lane can be not void), and all
forms that never vanish. -/
def Claim : Prop := ∀ (ρ : Roots) (ω : Fq) (A : Mat) (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256))
    (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq),
  ρ.Good → ω ^ 3 = 1 → ω ≠ 1 → pickX.Good → pickR.Good → (pickX fun _ => true).isSome → (pickR fun _ => true).isSome →
  (∀ b b' x j, forms b b' x j ≠ 0) →
  let l := given (lane ρ ω A pickX pickR forms) (·.2.2 = true)
  l.map (fun o => (o.1, o.2.1)) = (l.map (·.1)).bind fun o => (do
    let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (o, (xi, e, u)))
/-- **Range.** The range test's product is a non-square exactly when the bits' value is below `q`, and its law for a uniform
nonzero coin depends on the bits through that verdict alone. -/
def Range : Prop := (∀ (b : Fin 23 → Bool) (t : Fq), t ≠ 0 → (IsSquare (rangeProduct b t) ↔ ¬ value b < q)) ∧
  ∀ b b' : Fin 23 → Bool, (value b < q ↔ value b' < q) →
    nonzero.map (rangeProduct b) = nonzero.map (rangeProduct b')
/-- **Rounding.** For one coefficient, let `D = x - R`, `ϑ = ⌊(q - D + 512)/1024⌋`, `wrap = [⌊R/1024⌋ ≥ ϑ]`, and the borrow
`B = [R mod 16 - u - wrap < 0]`. Then `D + R - q·wrap` is the lift of `x` into `[o, o + q)` (`lift`), and the circuit's digits
`E = R mod 16 - u - wrap + 16 B` are the model's, `digits D (rounded D x u)`. -/
def Rounding : Prop := ∀ (x R : Fq) (u : ZMod 16),
  let D := x - R
  let wrap : ℕ := if (q - D.val + 512) / 1024 ≤ R.val / 1024 then 1 else 0
  let e : ℤ := ((R.val % 16 : ℕ) : ℤ) - u.val - wrap
  ((D.val : ℤ) + R.val - q * wrap = lift D x) ∧
    (((e + 16 * (if e < 0 then 1 else 0) : ℤ) : Fq) = ((-((D.val : ZMod 16)) - (u - lift D x)).val : Fq))
end GyreHelped.Ahead
