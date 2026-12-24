import GyreHelped.Proof.AheadRoots
/-! # Ahead: moving the coins of a lane

A move flips the sign of some bit coins, multiplies some trit coins by powers of `ω`, and multiplies the coins of the range
tests and the character tests by units. It keeps every opened square and cube, so the coordinator names the same roots;
it sets each bit and each trit digit to a chosen target. -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common
open scoped BigOperators

/-- `ω` as a unit (`1` if `ω = 0`, which the claims exclude). -/
def omegaU (ω : Fq) : Fqˣ := if h : ω = 0 then 1 else Units.mk0 ω h

theorem omegaU_val {ω : Fq} (h : ω ≠ 0) : (omegaU ω : Fq) = ω := by rw [omegaU, dif_neg h, Units.val_mk0]

section Move
variable (ρ : Roots) (ω : Fq)

/-- The digit of the trit at a place: the trit plus one, in `ℤ/3`. -/
def tritDigit (z : Draw) (p : TritPlace) : ZMod 3 := digitOf ω (ρ.cube (pwOf z) p) (z.2.1 p)

theorem tritOf_eq (z : Draw) (p : TritPlace) : tritOf ρ ω z p = ((tritDigit ρ ω z p).val : ℤ) - 1 := by
  unfold tritOf tritDigit digitOf
  split_ifs <;> decide

/-- The move to the bits `bitT` and trit digits `trT`, with the factors `cx`, `cr` and `cτ` on the other coins. -/
def moveDraw (bitT : BitPlace → Bool) (trT : TritPlace → ZMod 3) (cx : Fin 1292 → Fqˣ) (cr : Fin 1550 → Fqˣ)
    (cτ : Vec 6 (Fin 3 → Fqˣ)) (z : Draw) : Draw :=
  (fun p => if bitT p = bitOf ρ z p then z.1 p else -z.1 p,
   fun p => omegaU ω ^ (trT p - tritDigit ρ ω z p).val * z.2.1 p,
   fun c => z.2.2.1 c * cx c, fun c => z.2.2.2.1 c * cr c, fun k j => z.2.2.2.2 k j * cτ k j)

variable {ρ ω}

theorem pwOf_moveDraw (h3 : ω ^ 3 = 1) (bitT : BitPlace → Bool) (trT : TritPlace → ZMod 3) (cx : Fin 1292 → Fqˣ)
    (cr : Fin 1550 → Fqˣ) (cτ : Vec 6 (Fin 3 → Fqˣ)) (z : Draw) :
    pwOf (moveDraw ρ ω bitT trT cx cr cτ z) = pwOf z := by
  have hω0 : ω ≠ 0 := fun e => by simp [e] at h3
  unfold pwOf moveDraw
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · dsimp only
    split_ifs <;> simp
  · dsimp only
    rw [Units.val_mul, Units.val_pow_eq_pow_val, omegaU_val hω0, mul_pow, ← pow_mul, mul_comm _ 3, pow_mul, h3, one_pow,
      one_mul]

/-- The named square root at a place is a root of the opened square. -/
theorem sq_root (hρ : ρ.Good) (z : Draw) (p : BitPlace) : ρ.sq (pwOf z) p ^ 2 = (z.1 p : Fq) ^ 2 :=
  hρ.1 (pwOf z) p (pow_ne_zero 2 (z.1 p).ne_zero) ⟨z.1 p, sq _⟩

/-- The named cube root at a place is a root of the opened cube, and is not zero. -/
theorem cube_root (hρ : ρ.Good) (z : Draw) (p : TritPlace) :
    ρ.cube (pwOf z) p ^ 3 = (z.2.1 p : Fq) ^ 3 ∧ ρ.cube (pwOf z) p ≠ 0 := by
  have e : ρ.cube (pwOf z) p ^ 3 = (z.2.1 p : Fq) ^ 3 := hρ.2 (pwOf z) p (pow_ne_zero 3 (z.2.1 p).ne_zero) ⟨z.2.1 p, rfl⟩
  refine ⟨e, fun h0 => (z.2.1 p).ne_zero ?_⟩
  have : (z.2.1 p : Fq) ^ 3 = 0 := by rw [← e, h0]; ring
  exact pow_eq_zero_iff (by norm_num) |>.1 this

theorem bitOf_moveDraw (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (bitT : BitPlace → Bool) (trT : TritPlace → ZMod 3)
    (cx : Fin 1292 → Fqˣ) (cr : Fin 1550 → Fqˣ) (cτ : Vec 6 (Fin 3 → Fqˣ)) (z : Draw) (p : BitPlace) :
    bitOf ρ (moveDraw ρ ω bitT trT cx cr cτ z) p = bitT p := by
  unfold bitOf
  rw [pwOf_moveDraw h3]
  show decide (((if bitT p = bitOf ρ z p then z.1 p else -z.1 p : Fqˣ) : Fq) = ρ.sq (pwOf z) p) = bitT p
  by_cases h : bitT p = bitOf ρ z p
  · rw [if_pos h, h]; rfl
  · rw [if_neg h, Units.val_neg, decide_neg_eq (z.1 p).ne_zero (sq_root hρ z p)]
    have : bitT p = !bitOf ρ z p := by cases hb : bitT p <;> cases hc : bitOf ρ z p <;> simp_all
    rw [this]; rfl

theorem tritDigit_moveDraw (hρ : ρ.Good) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (bitT : BitPlace → Bool)
    (trT : TritPlace → ZMod 3) (cx : Fin 1292 → Fqˣ) (cr : Fin 1550 → Fqˣ) (cτ : Vec 6 (Fin 3 → Fqˣ)) (z : Draw)
    (p : TritPlace) : tritDigit ρ ω (moveDraw ρ ω bitT trT cx cr cτ z) p = trT p := by
  have hω0 : ω ≠ 0 := fun e => by simp [e] at h3
  unfold tritDigit
  rw [pwOf_moveDraw h3]
  obtain ⟨hc3, hc0⟩ := cube_root hρ z p
  show digitOf ω (ρ.cube (pwOf z) p) ((omegaU ω ^ (trT p - tritDigit ρ ω z p).val * z.2.1 p : Fqˣ) : Fq) = trT p
  rw [Units.val_mul, Units.val_pow_eq_pow_val, omegaU_val hω0, digitOf_pow h3 h1 hc0 hc3.symm, ZMod.natCast_zmod_val]
  unfold tritDigit
  ring

/-- Turning a trit coin by the difference and back restores it. -/
theorem omega_pow_neg_add (h3 : ω ^ 3 = 1) (x : ZMod 3) : omegaU ω ^ ((-x).val + x.val) = 1 := by
  have hω0 : ω ≠ 0 := fun e => by simp [e] at h3
  have hu : omegaU ω ^ 3 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, omegaU_val hω0, h3, Units.val_one])
  fin_cases x
  · rfl
  · show omegaU ω ^ 3 = 1; exact hu
  · show omegaU ω ^ 3 = 1; exact hu

end Move
end GyreHelped.Ahead
