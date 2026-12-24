import NistP.Protocol.Standards.BitsThm
import NistP.Protocol.Points
import NistP.Spec.P384
import NistP.Spec.P521
import Theorems.Rfc6979.Conversions

/-!
# The curves of the executable specification are those of SP 800-186, with the addition of SEC 1
-/
namespace NistP.Tie
open Curve Standards Standards.GF Standards.Sec1

/-- STATUS: The numbers of the executable specification are the values of SP 800-186, 3.2.1.4 and 3.2.1.5, with `a = p - 3` and `h = 1`. -/
theorem Nist.numbers {K : Fq} {T : Domain K} {c : Params} (h : Nist T c) :
    K.q = c.p ∧ Fq.val T.a = c.p - 3 ∧ Fq.val T.b = c.b ∧ Point.val (some T.G) = c.g ∧ T.n = c.n ∧ T.h = 1 := by
  cases h <;> decide +kernel

/-- STATUS: `p`, `a`, `b`, `G` and `n` have the decimal values that SP 800-186 prints beside the hexadecimal ones, and the traces are those that it lists. -/
theorem decimal : let numbers (c : Params) := [c.p, c.p - 3, c.b, c.gx, c.gy, c.n, c.p + 1 - c.n]
    numbers params384 = [
    39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319,
    39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112316,
    27580193559959705877849011840389048093056905856361568521428707301988689241309860865136260764883745107765439761230575,
    26247035095799689268623156744566981891852923491109213387815615900925518854738050089022388053975719786650872476732087,
    8325710961489029985546751289520108179287853048861315594709205902480503199884419224438643760392947333078086511627871,
    39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643,
    1388124618062372383606759648309780106643088307173319169677] ∧ numbers params521 = [
    6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151,
    6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057148,
    1093849038073734274511112390766805569936207598951683748994586394495953116150735016013708737573759623248592132296706313309438452531591012912142327488478985984,
    2661740802050217063228768716723360960729859168756973147706671368418802944996427808491545080627771902352094241225065558662157113545570916814161637315895999846,
    3757180025770020463545507224491183603594455134769762486694567779615544477440556316691234405012945539562144444537289428522585666729196580810124344277578376784,
    6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449,
    657877501894328237357444332315020117536923257219387276263472201219398408051703] := by decide +kernel

private theorem domain_ext {p q : ℕ} [NeZero p] [NeZero q] {A : Domain (.prime p)} {B : Domain (.prime q)}
    (h : p = q ∧ A.a.val = B.a.val ∧ A.b.val = B.b.val ∧ A.G.1.val = B.G.1.val ∧ A.G.2.val = B.G.2.val ∧ A.n = B.n ∧ A.h = B.h) :
    (⟨_, A⟩ : Σ K, Domain K) = ⟨_, B⟩ := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := A
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := B
  obtain ⟨rfl, a, b, x, y, rfl, rfl⟩ := h
  cases GF.ext a; cases GF.ext b; cases GF.ext x; cases GF.ext y; rfl

theorem domains : (⟨_, domain P384⟩ : Σ K, Domain K) = ⟨_, Sp800186.P384⟩ ∧ (⟨_, domain P521⟩ : Σ K, Domain K) = ⟨_, Sp800186.P521⟩ :=
  ⟨domain_ext (by decide +kernel), domain_ext (by decide +kernel)⟩

theorem Nist.exists_curve {K : Fq} {T : Domain K} {c : Params} (h : Nist T c) :
    ∃ C : Curve, c = C.toParams ∧ (⟨K, T⟩ : Σ K, Domain K) = ⟨_, domain C⟩ ∧ 8 * C.bytes < C.bits + 8 := by
  cases h
  exacts [⟨P384, rfl, domains.1.symm, by decide⟩, ⟨P521, rfl, domains.2.symm, by decide⟩]

section
variable {C : Curve}

instance : OddPrime C.p := ⟨C.p_prime, C.two_lt_p⟩
instance : OddPrime C.n := ⟨C.n_prime, C.two_lt_n⟩

private theorem clog2_eq {x k : ℕ} (h : 2 ^ (k - 1) < x) (h' : x < 2 ^ k) (hk : 0 < k) : clog2 x = k := by
  rw [clog2_eq_clog]
  exact le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).2 h'.le) (by have := (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).2 h; omega)

theorem clog2_n : clog2 C.n = C.bits := clog2_eq C.n_lower (C.n_lt_p.trans C.p_upper) (by have := C.bits_large; omega)
theorem clog2_p : clog2 C.p = C.bits := clog2_eq C.p_lower C.p_upper (by have := C.bits_large; omega)

theorem qlen_n : Rfc6979.qlen C.n = C.bits := by
  have := C.bits_large
  have h := Rfc6979.qlen_least C.n
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (C.n_lower.trans h.1)
  have := h.2 (C.n_lt_p.trans C.p_upper)
  omega

theorem mlen_p (hL : 8 * C.bytes < C.bits + 8) : mlen (.prime C.p) = C.bytes := by
  have := C.bits_le
  rw [mlen, Fq.q, clog2_p, ceilDiv]; omega

@[simp] theorem toZMod_element (x : C.F) : toZMod (element x) = x := toZMod_ofZMod x
@[simp] theorem val_element (x : C.F) : (element x).val = x.val := (val_ofNat _).trans (Nat.mod_eq_of_lt x.val_lt)
@[simp] theorem element_toZMod (x : GF C.p) : element (toZMod x) = x := toZMod_injective (toZMod_element _)
theorem val_toZMod {p : ℕ} [NeZero p] (x : GF p) : (toZMod x).val = x.val := ZMod.val_cast_of_lt x.val_lt

@[simp] theorem coords_zero : toPoint (0 : C.Point) = none := rfl

theorem coords_of_isAff {P : C.Point} {x y : C.F} (h : IsAff P x y) : toPoint P = some (element x, element y) := by
  obtain ⟨h, rfl⟩ := h; rfl

theorem val_coords (P : C.Point) : (toPoint P).val = C.toExec P := by
  cases P
  exacts [rfl, congrArg some (Prod.ext (val_element _) (val_element _))]

theorem coords_injective : Function.Injective (toPoint (C := C)) := fun P Q h =>
  toExec_injective (by rw [← val_coords, h, val_coords])

theorem coords_eq_none {P : C.Point} : toPoint P = none ↔ P = 0 := coords_injective.eq_iff' coords_zero

theorem coords_eq_some {P : C.Point} {x y : GF C.p} : toPoint P = some (x, y) ↔ IsAff P (toZMod x) (toZMod y) := by
  refine ⟨fun e => ?_, fun h => by simpa using coords_of_isAff h⟩
  obtain ⟨a, b, h⟩ := exists_isAff (P := P) (by rintro rfl; cases e)
  rw [coords_of_isAff h] at e
  cases e; simpa using h

theorem coords_G : toPoint C.G = some (base C) := coords_eq_some.2 (by simpa using C.G_isAff)

private theorem cast (k : ℕ) : toZMod (no_index (OfNat.ofNat k) : GF C.p) = k := toZMod_ofNat k

theorem onCurve_iff_coords {Q : Point (.prime C.p)} : (curve C).OnCurve Q ↔ ∃ P : C.Point, toPoint P = Q := by
  rcases Q with _ | ⟨x, y⟩
  · exact iff_of_true trivial ⟨0, rfl⟩
  have : (curve C).OnCurve (some (x, y)) ↔ toZMod y ^ 2 = toZMod x ^ 3 + (-3) * toZMod x + C.b := by
    simp only [curve, Standards.Curve.OnCurve, Weierstrass.OnCurve, ← toZMod_injective.eq_iff, toZMod_add, toZMod_mul, toZMod_pow, toZMod_neg, cast,
      toZMod_ofNat, Nat.cast_ofNat]
  exact this.trans ⟨fun h => (exists_isAff_of_eqn h).imp fun _ => coords_eq_some.2, fun ⟨_, h⟩ => (coords_eq_some.1 h).eqn⟩

theorem add_coords (P Q : C.Point) : (curve C).add (toPoint P) (toPoint Q) = toPoint (P + Q) := by
  rcases e₁ : toPoint P with _ | ⟨x₁, y₁⟩
  · rw [coords_eq_none.1 e₁, zero_add]; rfl
  rcases e₂ : toPoint Q with _ | ⟨x₂, y₂⟩
  · rw [coords_eq_none.1 e₂, add_zero, e₁]; rfl
  have h₁ := coords_eq_some.1 e₁
  have h₂ := coords_eq_some.1 e₂
  have div (a b : GF C.p) : toZMod (a / b) = toZMod a * (toZMod b)⁻¹ := (toZMod_mul a b⁻¹).trans (by rw [toZMod_inv])
  simp only [curve, Standards.Curve.add, Weierstrass.add]
  split_ifs with h hx
  · rw [h.1, h.2, toZMod_neg] at h₁
    rw [h₁.point_eq h₂.neg, neg_add_cancel]; rfl
  · subst hx
    obtain rfl : P = Q := ((h₁.x_eq_iff h₂).1 rfl).resolve_right fun e =>
      h ⟨rfl, toZMod_injective (by rw [toZMod_neg]; exact (h₁.unique (e ▸ h₂.neg)).2)⟩
    have h2 : 2 * toZMod y₁ ≠ 0 := mul_ne_zero C.two_ne_zero_F (y_ne_zero h₁)
    refine (coords_eq_some.2 ?_).symm
    simp only [toZMod_sub, toZMod_mul, toZMod_add, toZMod_pow, toZMod_neg, div, cast, Nat.cast_ofNat, sub_sub _ (toZMod x₁) (toZMod x₁), ← two_mul]
    exact h₁.double h2 (inv_mul_cancel_right₀ h2 _)
  · have : toZMod x₂ - toZMod x₁ ≠ 0 := sub_ne_zero.2 fun e => hx (toZMod_injective e).symm
    refine (coords_eq_some.2 ?_).symm
    simp only [toZMod_sub, toZMod_mul, toZMod_pow, div]
    exact h₁.add h₂ (fun e => hx (toZMod_injective e)) (by field_simp; ring)

theorem mul_coords (k : ℕ) (P : C.Point) : (curve C).mul k (toPoint P) = toPoint (k • P) :=
  iterate_nsmul (fun a P => a = toPoint P) rfl rfl (by rintro _ _ P Q rfl rfl; exact add_coords P Q) k

theorem mul_G (k : ℕ) : (curve C).mul k (some (base C)) = toPoint (k • C.G) := coords_G ▸ mul_coords k C.G

end

variable {K : Fq} {T : Domain K} {c : Params}

/-- STATUS: The lengths that the standards derive from `n` and `p` are `bits` and `bytes`: the binary length of `n` (RFC 6979, FIPS 186-5) and `⌈log₂ n⌉`,
the former rounded up to octets, and the octets of a field element. -/
theorem Nist.lengths (h : Nist T c) : (Rfc6979.qlen T.n = c.bits ∧ Fips186.len T.n = c.bits ∧ clog2 T.n = c.bits) ∧ Fips186.octetLength T.n = c.bytes ∧
    Rfc6979.rolen T.n = c.bytes ∧ mlen K = c.bytes := by
  cases h <;> decide +kernel

/-- STATUS: On points of the curve, the executable addition and multiplication by `k` are those of SEC 1, 2.2.1, and the results are points of the curve. -/
theorem Nist.group (h : Nist T c) {P Q : Point K} (hP : T.OnCurve P) (hQ : T.OnCurve Q) (k : ℕ) :
    c.add P.val Q.val = (T.add P Q).val ∧ c.mul k P.val = (T.mul k P).val ∧
      T.OnCurve (T.add P Q) ∧ T.OnCurve (T.mul k P) ∧ T.OnCurve (some T.G) := by
  obtain ⟨C, rfl, ⟨⟩, -⟩ := h.exists_curve
  obtain ⟨P, rfl⟩ := onCurve_iff_coords.1 hP
  obtain ⟨Q, rfl⟩ := onCurve_iff_coords.1 hQ
  simp only [add_coords, mul_coords, ← coords_G, val_coords, toExec_add, toExec_mul, onCurve_iff_coords, exists_apply_eq_apply, and_self]

end NistP.Tie
