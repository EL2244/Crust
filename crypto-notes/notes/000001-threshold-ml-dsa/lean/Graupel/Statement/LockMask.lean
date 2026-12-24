import Graupel.Statement.Lock
/-! # Graupel: the mask of the lock

By the specification's account, the parties' shares of the lock add up to the encoded unlock strings plus `Q` times the
mask

  `Λ = Σ_{j<4} P^j B_j g_j δ / P^4 + (1 - b) B_4 g_4 / P`  modulo 1,

up to the errors of the ciphertexts and the parties' noise. Here `δ = v - v'` is the error in the value that the
coordinator reported and `b` is the verdict of the rejection test. That step, from the shares (`Graupel.lockValues`)
to this mask, is not proved here or in `Graupel.Statement.LockHides`, whose games start from the mask.

The mask is zero if `δ = 0` and `b = 1`. Otherwise exactly one secret *leads*: its term is a nonzero multiple of
`B_j g_j / P`, which is the form of a module-LWE sample modulo `P`. This file defines the mask, the leading secret,
and how a reduction plants its samples in the matrices. It then states the facts of algebra on which the proof of hiding
rests. No game appears here. -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common

/-! ## The mask and what a place shows -/
/-- The product `B g` at a place, over the integers, with `B` read on `[-384, 384]`. -/
def product (B : LockMatrix) (g : LockSecret) (x : LockPlace) : ℤ :=
  lockDot (fun c i => (B x.divNat c i).valMinAbs) g x.modNat
/-- The mask at a place, for `d = δ` and `r = 1 - b`. -/
def mask (B : Fin 5 → LockMatrix) (g : Fin 5 → LockSecret) (d r : ℤ) (x : LockPlace) : ℝ :=
  ∑ j : Fin 4, (P : ℝ) ^ j.val * product (B j.castSucc) (g j.castSucc) x * d / P4 + r * product (B 4) (g 4) x / P
/-- A place is opened modulo `2 ^ 11`. -/
abbrev Symbol := ZMod (2 ^ 11)
/-- A discrete Gaussian integer of width `σ` around `2 ^ 11 V`, for a real value `V` that is read modulo 1. -/
def noisy (σ V : ℝ) : PMF ℤ := gauss σ (2 ^ 11 * V)
/-- The same modulo `2 ^ 11`. -/
def noisyMod (σ V : ℝ) : PMF (ZMod (2 ^ 11)) := (noisy σ V).map fun y => (y : ZMod (2 ^ 11))
/-- The honest parties' noise in two parts: a real error `f + k` of width 1.5, which moves `V` by `(f + k) / 769`, and
the rest, of width `σ`. The first part is the error of the module-LWE sample. -/
def noisyReal (N : ℕ) [NeZero N] (σ V : ℝ) : PMF ℤ :=
  (realError N).bind fun w => noisy σ (V + (gridPoint w.1 + w.2) / 769)

/-! ## The leading secret -/
/-- What is fixed once the challenge of an attempt is chosen: which of the 16 candidates it is, the true value `v`, and
the verdict of the rejection test for each range of `v`. -/
structure Picked where (pick : Fin 16) (v : Fin P4) (accepts : Fin 32 → Bool)
/-- `δ = v - v'`. -/
def Picked.delta (a : Picked) (v' : Fin P4) : ℤ := a.v.val - v'.val
/-- `1 - b`, where `b` is the verdict at the range of the reported value `v'`. -/
def Picked.rejected (a : Picked) (v' : Fin P4) : ℤ := if a.accepts (rangeOf v') then 0 else 1
/-- The secret that leads: `g_(3 - n)` if `P ^ n` is the power of `P` in `δ ≠ 0`, and `g_4` if `δ = 0` and the attempt is
rejected. No secret leads if the lock opens. -/
def lead (d r : ℤ) : Option (Fin 5) :=
  if d ≠ 0 then some (.ofNat 5 (3 - padicValInt P d)) else if r ≠ 0 then some 4 else none
/-- The order in which the proof replaces the five secrets. -/
def order : Fin 5 → Fin 5 := ![3, 2, 1, 0, 4]
/-- The turn of each secret in that order. -/
def turn : Fin 5 → ℕ := ![3, 2, 1, 0, 4]

/-! ## Planting samples -/
/-- All matrices of one attempt and one commitment hash. -/
abbrev Family := LockTag → LockMatrix
instance : Fintype Family := inferInstance
/-- A reduction for `g_m` plants one matrix for each false digit that the coordinator may report, or one for `g_4`. -/
def plantCount (m : Fin 5) : ℕ := if m = 4 then 1 else P - 1
/-- The unit `e + 1` modulo `P`. -/
def unit (e : ℕ) : ZP := (e + 1 : ℕ)
/-- Plant `e` stands at the digit that differs from the true digit of `v` by `e + 1`. -/
def plantTag (m : Fin 5) (v : ℕ) (e : Fin (plantCount m)) : LockTag := (lockTag m v).map fun t => (t.1, t.2 - unit e)
/-- Plant `e` is the matrix `A e` divided by `e + 1`. The other matrices keep their values. -/
def plant (m : Fin 5) (v : ℕ) (F : Family) (A : Fin (plantCount m) → LockMatrix) : Family :=
  extend (plantTag m v) (fun e => (unit e)⁻¹ • A e) F

/-! ## Claims -/
/-- `x` is an integer. -/
def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z
/-- For `δ = P ^ n u ≠ 0` with `u` prime to `P`, digit `n` is the lowest false digit and `g_(3 - n)` leads. The terms of
higher secrets are integers, and the term of `g_(3 - n)` lies on the grid `1 / P` with the factor `u`. -/
def Leading : Prop := ∀ v v' : Fin P4, v ≠ v' → let d : ℤ := v.val - v'.val
  ∃ (n : ℕ) (u : ℤ), n ≤ 3 ∧ d = P ^ n * u ∧ ¬ (P : ℤ) ∣ u ∧ (∀ i < n, digitP i v = digitP i v') ∧
    (u : ZP) = digitP n v - digitP n v' ∧ digitP n v' ≠ digitP n v ∧ (∀ r, lead d r = some (.ofNat 5 (3 - n))) ∧
    lockTag (.ofNat 5 (3 - n)) v' = some (.ofNat 4 (3 - n), digitP n v') ∧
    ∀ (j : ℕ) (y : ℤ), j ≤ 3 → let t : ℝ := P ^ j * y * d / P4
      t = y * u * (P : ℝ) ^ ((j + n : ℤ) - 4) ∧ (3 - n < j → Whole t) ∧ (j = 3 - n → t = y * u / P)
/-- For `δ = 0` only `g_4` is left. No secret leads exactly if `δ = 0` and the attempt is accepted, and then the mask is 0. -/
def Level : Prop := ∀ (a : Picked) (v' : Fin P4), let d := a.delta v'; let r := a.rejected v'
  (d = 0 → v' = a.v ∧ lead d r = (if a.accepts (rangeOf a.v) then none else some 4) ∧
    ∀ B g x, mask B g d r x = r * product (B 4) (g 4) x / P) ∧
  (lead d r = none ↔ d = 0 ∧ r = 0) ∧ (lead d r = none → ∀ B g x, mask B g d r x = 0)
/-- Each false digit has a plant of its own, and a family with uniform plants is uniform. -/
def Plants : Prop := ∀ (m : Fin 5) (v : ℕ), Injective (plantTag m v) ∧
  (∀ t, t ∈ Set.range (plantTag m v) ↔
    (m = 4 ∧ t = none) ∨ ∃ k x, t = some (k, x) ∧ k.castSucc = m ∧ x ≠ digitP (3 - m) v) ∧
  (∀ e : Fin (plantCount m), Bijective fun a : LockMatrix => (unit e)⁻¹ • a) ∧
  (∀ F A e, unit e.val • plant m v F A (plantTag m v e) = A e) ∧
  ((unif Family).bind fun F => (unif (Fin (plantCount m) → LockMatrix)).map fun A => (plant m v F A, A)) =
    (unif Family).map fun F => (F, fun e => unit e.val • F (plantTag m v e))
/-- Where `g_k` leads, `g_m` changes the mask by integers alone. -/
def Vanishes (m k : Fin 5) : Prop := ∀ (a : Picked) v' B g x, let d := a.delta v'; let r := a.rejected v'
  lead d r = some k → Whole (mask B g d r x - mask B (update g m 0) d r x)
/-- Where `g_m` leads, the reported value names a plant, and `g_m` adds the planted sample's `A g_m / P` modulo 1. Where a
secret of a later turn leads, `g_m` vanishes. -/
def Adds : Prop := ∀ m : Fin 5,
  (∀ (a : Picked) v' (F : Family) g x, let d := a.delta v'; let r := a.rejected v'; let B := fun j => F (lockTag j v')
    lead d r = some m → ∃ e, plantTag m a.v e = lockTag m v' ∧ Whole (mask B g d r x - mask B (update g m 0) d r x -
      (lockDot (unit e.val • F (plantTag m a.v e) x.divNat) (fun k => (g m k : ZP)) x.modNat).val / P)) ∧
  ∀ k, turn m < turn k → Vanishes m k
/-- The order 3, 2, 1, 0, 4 is the only one in which each secret vanishes wherever a later secret leads. -/
def Forced : Prop := (∀ i, turn (order i) = i) ∧
  ∀ σ : Equiv.Perm (Fin 5), (∀ i j, i < j → Vanishes (σ i) (σ j)) ↔ ⇑σ = order
/-- A uniform sample makes the opened symbol exactly uniform. -/
def UniformSymbol : Prop := ∀ σ V : ℝ, σ ≠ 0 → noisyMod σ (V + 1 / 2 ^ 11) = (noisyMod σ V).map (· + 1) ∧
  ∀ (N : ℕ) [NeZero N], 2 ^ 11 ∣ N →
    ((unif (Fin N × ZP)).bind fun w => noisyMod σ (V + (gridPoint w.1 + w.2.val) / P)) = unif Symbol
/-- The facts of algebra above, which the proof of hiding uses. -/
def Steps : Prop := Leading ∧ Level ∧ Plants ∧ Adds ∧ Forced ∧ UniformSymbol
end Graupel.Lock
