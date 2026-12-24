import GyreHelped.Statement.Ahead
import GyreHelped.Proof.AheadTools
import GyreHelped.Proof.HandoffTools
/-! # Ahead: the lane as a map of its draws

A lane draws all its coins first and computes the rest. This file writes it as a map of one uniform draw, names the parts
that the proof reads (the squares and cubes, the bits and trits, the picks, the hidden values, `D` and the tests), and
turns the lane that is not void into a map of a uniform draw from the draws that give a lane that is not void. -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common
open scoped BigOperators ENNReal

/-- The draws of one lane: the coins of the bits, of the trits, of the range tests of the candidates for `ξ` and for `R`,
and of the character tests. -/
abbrev Draw := (BitPlace → Fqˣ) × (TritPlace → Fqˣ) × (Fin 1292 → Fqˣ) × (Fin 1550 → Fqˣ) × Vec 6 (Fin 3 → Fqˣ)
/-- The hidden values of a lane: `ξ`, `(m, -m')` and `u`. -/
abbrev Hid := Vec 5 Fq × Pair × Vec 6 (ZMod 16)

section Body
variable (ρ : Roots) (ω : Fq) (A : Mat) (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256))
  (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq)

/-- The opened squares and cubes. -/
def pwOf (z : Draw) : Powers := (fun p => (z.1 p : Fq) ^ 2, fun p => (z.2.1 p : Fq) ^ 3)
/-- The bit at a place. -/
def bitOf (z : Draw) (p : BitPlace) : Bool := decide ((z.1 p : Fq) = ρ.sq (pwOf z) p)
/-- The trit at a place. -/
def tritOf (z : Draw) (p : TritPlace) : ℤ :=
  if (z.2.1 p : Fq) = ρ.cube (pwOf z) p then 0 else if (z.2.1 p : Fq) = ω * ρ.cube (pwOf z) p then 1 else -1
/-- The bits of a candidate for `ξ`. -/
def bxOf (z : Draw) (i : Fin 1292) : Fin 23 → Bool := fun b => bitOf ρ z (.xi i b)
/-- The bits of a candidate for `R`. -/
def brOf (z : Draw) (k : Fin 1550) : Fin 23 → Bool := fun b => bitOf ρ z (.r k b)
/-- The bits of `u` at a coefficient. -/
def ubOf (z : Draw) (k : Fin (6 * 256)) : Fin 4 → Bool := fun b => bitOf ρ z (.u k b)
/-- The verdicts of the candidates for `ξ`. -/
def vxOf (z : Draw) : Fin 1292 → Bool := fun i => decide (value (bxOf ρ z i) < q)
/-- The verdicts of the candidates for `R`. -/
def vrOf (z : Draw) : Fin 1550 → Bool := fun k => decide (value (brOf ρ z k) < q)
/-- `ξ`, from the kept candidates. -/
def xiOf (z : Draw) (f : Fin (5 * 256) → Fin 1292) : Vec 5 Fq := fun i => (value (bxOf ρ z (f i)) : Fq)
/-- `m`. -/
def mOf (z : Draw) : Vec 5 ℤ := fun i =>
  tritOf ρ ω z (.m i 0) + 3 * tritOf ρ ω z (.m i 1) + 9 * ((value fun b => bitOf ρ z (.m i b) : ℕ) - 32)
/-- `m'`. -/
def m'Of (z : Draw) : Vec 6 ℤ := fun k =>
  tritOf ρ ω z (.m' k 0) + 3 * tritOf ρ ω z (.m' k 1) + 9 * (if bitOf ρ z (.m' k) then 1 else 0) - 5
/-- `u`. -/
def uOf (z : Draw) : Vec 6 (ZMod 16) := fun k => (value (ubOf ρ z k) : ℕ)
/-- `R`, from the kept candidates. -/
def rOf (z : Draw) (g : Fin (6 * 256) → Fin 1550) : Vec 6 Fq := fun k => (value (brOf ρ z (g k)) : Fq)
/-- `D = x - R`. -/
def dOf (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) : Vec 6 Fq :=
  scaled A (xiOf ρ z f) (image A (mOf ρ ω z, -m'Of ρ ω z)) (uOf ρ z) - rOf ρ z g
/-- The opened values of the character tests. -/
def testsOf (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) : Vec 6 (Fin 3 → Fq) := fun k j =>
  forms (brOf ρ z (g k)) (ubOf ρ z k) (dOf ρ ω A z f g k) j * (z.2.2.2.2 k j : Fq) ^ 2 *
    (2 * (if bitOf ρ z (.test k j) then ρ.sq (pwOf z) (.test k j) else -ρ.sq (pwOf z) (.test k j)) +
      3 * ρ.sq (pwOf z) (.test k j))
/-- What a lane that is not void gives. -/
def outSome (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) : Opened × Hid × Bool :=
  (⟨pwOf z, fun i => rangeProduct (bxOf ρ z i) (z.2.2.1 i), fun k => rangeProduct (brOf ρ z k) (z.2.2.2.1 k),
    dOf ρ ω A z f g, testsOf ρ ω A forms z f g⟩, (xiOf ρ z f, (mOf ρ ω z, -m'Of ρ ω z), uOf ρ z), true)
/-- What a void lane gives. -/
def outNone (z : Draw) : Opened × Hid × Bool :=
  (⟨pwOf z, fun i => rangeProduct (bxOf ρ z i) (z.2.2.1 i), fun k => rangeProduct (brOf ρ z k) (z.2.2.2.1 k), 0, 0⟩,
    (0, 0, 0), false)
/-- The lane's continuation after its draws. -/
def cont (z : Draw) : PMF (Opened × Hid × Bool) :=
  match pickX (vxOf ρ z), pickR (vrOf ρ z) with
  | some f, some g => pure (outSome ρ ω A forms z f g)
  | _, _ => pure (outNone ρ z)
/-- What a lane computes from its draws. -/
def body (z : Draw) : Opened × Hid × Bool :=
  match pickX (vxOf ρ z), pickR (vrOf ρ z) with
  | some f, some g => outSome ρ ω A forms z f g
  | _, _ => outNone ρ z

theorem cont_eq (z : Draw) : cont ρ ω A pickX pickR forms z = PMF.pure (body ρ ω A pickX pickR forms z) := by
  unfold cont body
  cases pickX (vxOf ρ z) <;> cases pickR (vrOf ρ z) <;> rfl

/-- The lane is the map of one uniform draw. -/
theorem lane_eq : lane ρ ω A pickX pickR forms = (unif Draw).map (body ρ ω A pickX pickR forms) := by
  have e : (unif Draw).map (body ρ ω A pickX pickR forms) = (unif Draw).bind (cont ρ ω A pickX pickR forms) := by
    rw [show cont ρ ω A pickX pickR forms = fun z => PMF.pure (body ρ ω A pickX pickR forms z) from
      funext (cont_eq ρ ω A pickX pickR forms)]
    rfl
  rw [e]
  simp only [unif_prod, PMF.bind_bind, PMF.bind_map]
  rfl

end Body
end GyreHelped.Ahead
