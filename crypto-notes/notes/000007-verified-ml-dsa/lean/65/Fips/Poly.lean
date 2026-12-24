import Fips.Rounding
import Ring.Fp
import Ring.Negacyclic
import Fips.Encode
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Sig.Polys
open Lean.Grind Sig Sig.Encode
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

/-- At one coefficient: h = [HighBits(Az − c t_1 2^d) ≠ w_1]. -/
def hintBit (r w1 : Int) : Bool := Rounding.highBits 261888 r != w1

theorem valid : Rounding.ValidGamma2 261888 := Or.inr (by decide)

theorem hint_unique (r w1 : Int) (h : Bool) (e : Rounding.useHint 261888 h r = w1) : h = hintBit r w1 := by
  have sp := Rounding.decompose_spec valid r
  have u := Rounding.useHint_cases valid h r
  rw [e] at u
  unfold hintBit
  simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceNeg] at sp u
  rcases u with ⟨rfl, u⟩ | ⟨rfl, -, u⟩ | ⟨rfl, -, u⟩
  · simp [u]
  · symm; rw [bne_iff_ne]; omega
  · symm; rw [bne_iff_ne]; omega

/-- (Av)_i for a matrix with ℓ = 5 columns. -/
def matVec {R : Type _} [CommRing R] (A : Nat → Nat → R) (v : Nat → R) (i : Nat) : R :=
  sumTo 5 (fun l => A i l * v l)

abbrev Rq := NP Fq

/-- Coefficient j, in [0, q). -/
def coef (a : Rq) (j : Nat) : Int := (a.coeff j).val

/-- The class of an integer polynomial given by its coefficients. -/
def ofInts (f : Nat → Int) : Rq := NP.ofCoeffs (fun j => (f j : Fq))

/-- The class of an element of ℤ[X]/(X^256 + 1). -/
def toq (c : NP Int) : Rq := NP.map NP.isHom_intCast c

theorem coef_range (a : Rq) (j : Nat) : 0 ≤ coef a j ∧ coef a j < 𝐪 := by
  have := (a.coeff j).val_lt
  unfold coef; omega

theorem coef_add (a b : Rq) (j : Nat) : coef (a + b) j = (coef a j + coef b j) % 𝐪 := by
  have : ((a + b).coeff j).val = ((a.coeff j).val + (b.coeff j).val) % 𝐪ₙ := ZP.val_add _ _
  unfold coef; omega

theorem coef_zero (j : Nat) : coef 0 j = 0 := by
  have : (0 : Rq).coeff j = 0 := NP.zero_f _
  unfold coef; rw [this, ZP.val_zero]; rfl

theorem coef_ofInts (f : Nat → Int) {j : Nat} (hj : j < 256) : coef (ofInts f) j = f j % 𝐪 := by
  unfold coef ofInts
  rw [NP.coeff_ofCoeffs _ hj]
  exact ZP.val_intCast _

theorem ofInts_congr {f g : Nat → Int} (h : ∀ j, j < 256 → f j % 𝐪 = g j % 𝐪) : ofInts f = ofInts g :=
  NP.ext_coeff (fun j hj => by
    unfold ofInts
    rw [NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj]
    exact (ZP.intCast_eq_iff _ _).2 (h j hj))

theorem ofInts_coef (a : Rq) : ofInts (coef a) = a :=
  NP.ext_coeff (fun j hj => by
    unfold ofInts coef
    rw [NP.coeff_ofCoeffs _ hj]
    exact ZP.intCast_val _)

theorem ofInts_cmod (a : Rq) : ofInts (fun j => cmod (coef a j) 𝐪) = a := by
  rw [← ofInts_coef a]
  exact ofInts_congr (fun j hj => by
    rw [ofInts_coef]; have := cmod_q (coef a j); omega)

theorem norm_centred (z : Int) (h : -4190208 ≤ z ∧ z ≤ 4190208) : Rounding.norm z = z.natAbs := by
  simp only [Rounding.norm_eq, Rounding.modpm]; split <;> omega

/-- Az − c t_1 2^d, for z given by integer coefficients. -/
def approx (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z : Nat → Nat → Int) (i : Nat) : Rq :=
  matVec A (fun l => ofInts (z l)) i - c * t1 i * 8192

/-- UseHint on the whole vector. -/
def useHints (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (i j : Nat) : Int := Rounding.useHint 261888 (h i j) (coef (approx A t1 c z i) j)

/-- ‖z‖∞ < γ₁ − β. -/
def ShortZ (z : Nat → Nat → Int) : Prop := ∀ l, l < 5 → ∀ j, j < 256 → Rounding.norm (z l j) < 524288 - 196

instance (z : Nat → Nat → Int) : Decidable (ShortZ z) := by unfold ShortZ; infer_instance

theorem useHints_range (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (i j : Nat) : 0 ≤ useHints A t1 c z h i j ∧ useHints A t1 c z h i j < 16 :=
  Rounding.useHint_range valid _ _

theorem coef_toq (a : NP Int) (j : Nat) : coef (toq a) j = a.coeff j % 𝐪 := ZP.val_intCast _

theorem coef_sub (a b : Rq) (j : Nat) : coef (a - b) j = (coef a j - coef b j) % 𝐪 := by
  have e := coef_add (a - b) b j
  rw [show a - b + b = a by grind] at e
  have := coef_range (a - b) j
  omega

end Sig.Polys
