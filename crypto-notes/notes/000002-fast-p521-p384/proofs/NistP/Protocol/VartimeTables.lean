import NistP.Protocol.VartimeApi
import NistP.Models.Vartime.P384AdxTables

/-!
# From formulas to bytes, for public inputs

The field-level models of `NistP.Models.Vartime.Sum` (tables of 16 odd multiples made at the call,
constant tables of `G` and `2^h G`, the loop in tangent coordinates) are put under the models on bytes
of `NistP.Protocol.VartimeApi`. This covers the plain design, and the signed design for P-384. The complete
sums and the inversions are assumed right; decoding, the last conversion and the comparisons are
in the group, as there. Other designs differ in their tables or loops;
their instances are in `NistP.Protocol.VartimeBackends384` and the files beside it.
-/
namespace NistP.Vartime
open Curve Shell Api Models.Vartime Formulas
variable {C : Curve} {make : C.F → C.F → C.F → List C.F} {w ng nh : ℕ} {g h : ℕ → C.F × C.F}

/-- STATUS: With a right program for tables of odd multiples and right constant tables, the field-level
model of the variable-time sum, in both ways of handling signs, returns `Z = 0` or Jacobian coordinates
of the sum for every list of steps that passes the check, as the models on bytes require. -/
def tableSummer (hm : MakesTables make) (hc : Constants w ng nh g h) (signed two : Bool)
    (most top : ℕ) (recode : List ℤ → List PosStep) : Summer C w :=
  .ofCoords [16, if two then 16 else 0, ng, nh] most top recode
    (fun p q => if signed then coreSumSigned make two p q g h else coreSum make two p q g h)
    (fun _ _ => by cases signed <;> rfl)
    fun h₀ h₁ hs => by
      cases signed
      exacts [coreSum_correct hm h₀ (fun _ => h₁) hc hs, coreSumSigned_correct hm h₀ (fun _ => h₁) hc hs]

/-- STATUS: With the formulas of the plain design for tables, doublings and additions and with right
constant tables, the models of the seven functions for public inputs equal their specifications, for
any recoders and any proposals for short pairs, given complete sums and an inversion modulo `n`,
ECDSA signatures of `2 L` bytes and, for prepared points, a second point that is `2^h` times the first. -/
theorem portable_publicApi {ng₂ : ℕ} (hc₂ : Constants (halfBits C.toParams) ng₂ 0 g h)
    (hc : Constants (halfBits C.toParams) ng nh g h) (most top : ℕ)
    (recode recode' : List ℤ → List PosStep) (hint : C.S → Hint) (sh : Shell C) :
    let hm := makePortable_ok (C := C) (mul_inv_cancel₀ C.two_ne_zero_F)
    PublicApi (tableSummer hm hc₂ false false most top recode).sum2
      (tableSummer hm hc false true most top recode').sum4 (fun s e => plainSetup (hint e) s e) sh :=
  publicApi (Summer.isSum _).1 (Summer.isSum _).2 (soundSetup hint).1 sh

/-- STATUS: The same, under the same conditions, for the formulas of the signed design for P-384, with the
stored tables. -/
theorem p384Adx_publicApi (recode recode' : List ℤ → List PosStep) (hint : P384.S → Hint)
    (sh : Shell P384) :
    let hc := P384Adx.constants
    let hc₂ : Constants 192 256 0 (P384Adx.pair 0) (P384Adx.pair 1) := ⟨hc.g, nofun⟩
    PublicApi (tableSummer makeSteps_ok hc₂ true false 120 384 recode).sum2
      (tableSummer makeSteps_ok hc true true 120 384 recode').sum4
      (fun s e => plainSetup (hint e) s e) sh :=
  publicApi (C := P384) (Summer.isSum _).1
    ((by decide : 192 = halfBits P384.toParams) ▸ (Summer.isSum _).2) (soundSetup hint).1 sh

/-- Right constant tables exist for all sizes up to `n / 2`. -/
theorem constants_exist (w ng nh : ℕ) (hg : 2 * ng ≤ C.n) (hh : 2 * nh ≤ C.n) : ∃ g h, Constants (C := C) w ng nh g h := by
  have ne {P : C.Point} (hP : P ≠ 0) {i : ℕ} (hi : 2 * i + 1 < C.n) : (2 * (i : ℤ) + 1) • P ≠ 0 := by
    rw [Ne, C.primeExponent.zsmul_eq_zero_iff, not_or]
    exact ⟨not_dvd_of_abs_lt (by omega) (by rw [abs_lt]; omega), hP⟩
  have hH : (2 : ℤ) ^ w • C.G ≠ 0 := by
    rw [← intCast_smul]
    push_cast
    exact smul_ne_zero (pow_ne_zero _ C.two_ne_zero_S) C.G_ne_zero
  have hn : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left C.two_lt_n.ne'
  let t := fun (P : C.Point) (i : ℕ) => let q := coords ((2 * (i : ℤ) + 1) • P); (q.1, 2 * q.2)
  exact ⟨t C.G, t _, fun i hi => ⟨_, _, isAff_coords (ne C.G_ne_zero (by omega)), rfl, rfl⟩,
    fun i hi => ⟨_, _, isAff_coords (ne hH (by omega)), rfl, rfl⟩⟩

end NistP.Vartime
