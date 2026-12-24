import Rejected.Roots
open Finset Polynomial
namespace Rejected.Norm
noncomputable section

theorem split (f : ℤ[X]) : ∃ A B : ℤ[X], ∀ (R : Type) [CommRing R] (x : R),
    aeval x f = aeval (x ^ 2) A + x * aeval (x ^ 2) B := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨A, B, h⟩ := hp
    obtain ⟨A', B', h'⟩ := hr
    refine ⟨A + A', B + B', fun R _ x => ?_⟩
    rw [map_add, map_add, map_add, h, h']; ring
  | monomial n a =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨monomial k a, 0, fun R _ x => ?_⟩
      rw [aeval_monomial, aeval_monomial, map_zero, pow_mul]; ring
    · refine ⟨0, monomial k a, fun R _ x => ?_⟩
      rw [aeval_monomial, aeval_monomial, map_zero, pow_succ, pow_mul]; ring

theorem aeval_cast {R : Type} [CommRing R] (k : ℤ) (f : ℤ[X]) : aeval (k : R) f = ((eval k f : ℤ) : R) := by
  have := aeval_algebraMap_apply_eq_algebraMap_eval (A := R) k f
  rwa [eq_intCast, eq_intCast] at this

theorem pow_shift {R : Type} [CommRing R] (e s : ℕ) (x : R) (hx : x ^ 2 ^ (e + 1) = -1) :
    x ^ (2 * (2 ^ e + s) + 1) = - x ^ (2 * s + 1) := by
  have : 2 * (2 ^ e + s) + 1 = 2 ^ (e + 1) + (2 * s + 1) := by rw [pow_succ]; ring
  rw [this, pow_add, hx]; ring

/-- The norm of f modulo X^(2^e) + 1, in every commutative ring. -/
theorem univ_norm (e : ℕ) (f : ℤ[X]) : ∃ N : ℤ, ∀ (R : Type) [CommRing R] (x : R), x ^ 2 ^ e = -1 →
    ∏ s ∈ range (2 ^ e), aeval (x ^ (2 * s + 1)) f = (N : R) := by
  induction e generalizing f with
  | zero =>
    refine ⟨eval (-1) f, fun R _ x hx => ?_⟩
    rw [pow_zero, pow_one] at hx
    rw [pow_zero, prod_range_one, mul_zero, zero_add, pow_one, hx, ← aeval_cast]
    congr 2; push_cast; rfl
  | succ e ih =>
    obtain ⟨A, B, h⟩ := split f
    obtain ⟨N, hN⟩ := ih (A ^ 2 - X * B ^ 2)
    refine ⟨N, fun R _ x hx => ?_⟩
    rw [← hN R (x ^ 2) (by rw [← pow_mul, ← pow_succ']; exact hx)]
    rw [show 2 ^ (e + 1) = 2 ^ e + 2 ^ e by rw [pow_succ]; ring, prod_range_add, ← prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    rw [pow_shift e s x hx, h, h R (-_), neg_sq, map_sub, map_mul, map_pow, map_pow, aeval_X,
      ← pow_mul x 2, mul_comm 2 (2 * s + 1), pow_mul x _ 2]
    ring

def pol (n : ℕ) (U : ℕ → ℤ) : ℤ[X] := ∑ t ∈ range n, monomial t (U t)

theorem aeval_pol {R : Type} [CommRing R] (x : R) (n : ℕ) (U : ℕ → ℤ) :
    aeval x (pol n U) = ∑ t ∈ range n, (U t : R) * x ^ t := by
  unfold pol
  rw [map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [aeval_monomial, eq_intCast]

theorem coeff_pol (n : ℕ) (U : ℕ → ℤ) (t : ℕ) : (pol n U).coeff t = if t < n then U t else 0 := by
  unfold pol
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  simp only [mem_range]

theorem lift_zeta : ∃ z : ℕ, q ^ 256 ∣ z ^ 256 + 1 ∧ z % q = 1753 % q :=
  ⟨194061784226415571461544097846642731827667749494297616549451639434617330280178387975787524641860977053876533454040914614691654340566351490947974226827764977272855708329533098584138087200627648589506752395183305779350712623010527197335378433590560115464741130653698224629431619545998080219154175727251427569554928004050015290609709068047546779351190517044007653314115260786540730845941065175282793616109470491953428747358822935377298682313205518340859021634681764685462846675887903527470285561616735532843585140938806846490284597180258283822142296581467773298059592068361508566699685350638030599026687759098338823363825278832880474100665019933402329735971821138092355535459412656939143575301163116390959778754835768366253194532461523475624183638089102197142317735371214347566028327366251438809698105627824278022980325255917082112289756995146116264673103184884347668142166611196442791101341154023439619916501793468548707666308519181369150289119502245070461051420882027879639131704241135818523516823186091402587998834767327651388367490587619100800949422926719024166461671085989929386129372777847550822430798716834669873181251114119629035364825912376862479169866896420845359578394038413998356836961250419869563843264226004305284693043139013881376032195962263881501000763394899121356374009996784969461021707215439268162878179381505121270980409549683744384913697939838528539376730749036913796607646301233462595360146746076468535673889838657650807274756631880657812938934978183469313499050848409520517732675384904591785019290617094050435796917345550515043176028118133652958914977294500522662449360281003682468636892203916320865636259572676351848176802508137260991867875744274604743573366874861600765663193286015931462996524724165913090448000722353903373235498725079819950947548589,
    Nat.dvd_of_mod_eq_zero (by decide +kernel), by decide +kernel⟩

end
end Rejected.Norm
