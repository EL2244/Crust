import Common.Tools.Given
import Graupel.Proof.IdealKeygen.Written.Coin
import Graupel.Proof.IdealKeygen.Written.Join
/-! # Graupel after the ideal key generation: the coin of the specification, given ρ, and the bounds at this coin -/
noncomputable section
namespace Graupel.IdealKeygen.Written
open Classical Function Finset Common Common.Threshold
open scoped ENNReal
set_option maxRecDepth 100000
theorem given_unif {Ω S : Type} [Fintype Ω] [Nonempty Ω] [Fintype S] [Nonempty S] (test : Ω → Prop) (g : S → Ω) (inj : Injective g)
    (onto : ∀ ω, test ω ↔ ω ∈ Set.range g) : Common.given (unif Ω) test = (unif S).map g := by
  have set : {x | test x} = Set.range g := Set.ext onto
  have m : (unif Ω).toOuterMeasure {x | test x} = Fintype.card S / Fintype.card Ω := by
    rw [set, PMF.toOuterMeasure_uniformOfFintype_apply, Set.card_range_of_injective inj]
  have s0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have c0 : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have nz : (unif Ω).toOuterMeasure {x | test x} ≠ 0 := by
    rw [m]; exact (ENNReal.div_pos s0 (ENNReal.natCast_ne_top _)).ne'
  ext x
  rw [given_apply nz, m, PMF.map_apply]
  by_cases h : test x
  · obtain ⟨s, rfl⟩ := (onto x).1 h
    rw [if_pos h, tsum_eq_single s (fun s' ne => if_neg fun e => ne (inj e).symm), if_pos rfl, PMF.uniformOfFintype_apply,
      PMF.uniformOfFintype_apply, ENNReal.inv_div (.inl (ENNReal.natCast_ne_top _)) (.inl c0), div_eq_mul_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel c0 (ENNReal.natCast_ne_top _), one_mul]
  · rw [if_neg h, zero_mul]
    exact (ENNReal.tsum_eq_zero.2 fun s => if_neg fun e => h ((onto x).2 ⟨s, e.symm⟩)).symm
theorem form (n : ℕ) : finFunctionFinEquiv.symm (⟨n % 256 ^ 32, Nat.mod_lt _ (by positivity)⟩ : Fin (256 ^ 32)) = bytes n := by
  refine funext fun i => Fin.ext ((finFunctionFinEquiv_symm_apply_val ..).trans ?_)
  show n % 256 ^ 32 / 256 ^ i.val % 256 = n / 256 ^ i.val % 256
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self n, ← pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ i.2)]
theorem number_eq (ρ : Key) : number ρ = (finFunctionFinEquiv ρ : Fin (256 ^ 32)) := (finFunctionFinEquiv_apply ρ).symm
theorem val_lt (ρ : Key) : number ρ < 256 ^ 32 := (number_eq ρ).trans_lt (Fin.is_lt _)
theorem bytes_iff (n : ℕ) (ρ : Key) : bytes n = ρ ↔ n % 256 ^ 32 = number ρ := by
  rw [← form, Equiv.symm_apply_eq, Fin.ext_iff, number_eq]
variable (P : ℕ) [NeZero P]
theorem low_lt (ω : Fin 12 → Fin P) : low P ω < P ^ 10 :=
  (finFunctionFinEquiv_apply fun k : Fin 10 => ω (k.castLE (by decide))).symm.trans_lt (Fin.is_lt _)
theorem whole (ω : Fin 12 → Fin P) : (finFunctionFinEquiv ω : ℕ) % P ^ 10 = low P ω := by
  have e : (finFunctionFinEquiv ω : ℕ) = low P ω + P ^ 10 * (ω 10 + P * ω 11) := by
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    show low P ω + ω 10 * P ^ 10 + ω 11 * P ^ 11 = _
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (low_lt P ω)]
/-- The two uniform numbers that the program draws. -/
abbrev Draws (ρ : Key) := Fin ((P ^ 10 - 1 - number ρ) / 256 ^ 32 + 1) × Fin (P ^ 2)
variable {P} (big : 256 ^ 32 ≤ P ^ 10) (ρ : Key)
include big
omit [NeZero P] in
theorem part_lt (x : Draws P ρ) : number ρ + 256 ^ 32 * x.1.val < P ^ 10 := by
  have a := (Nat.mul_le_mul_left (256 ^ 32) (Nat.lt_succ_iff.1 x.1.2)).trans (Nat.mul_div_le _ _)
  have b := val_lt ρ
  omega
/-- The program: the digits in base P of ρ + 2 ^ 256 h + P ^ 10 r. -/
def build (x : Draws P ρ) : Fin 12 → Fin P := finFunctionFinEquiv.symm ⟨number ρ + 256 ^ 32 * x.1.val + P ^ 10 * x.2.val, by
  have a := part_lt big ρ x
  have b : P ^ 10 * (x.2.val + 1) ≤ P ^ 10 * P ^ 2 := Nat.mul_le_mul_left _ x.2.2
  rw [← pow_add, Nat.mul_succ] at b
  exact lt_of_lt_of_le (by omega) b⟩
theorem build_val (x : Draws P ρ) : (finFunctionFinEquiv (build big ρ x) : ℕ) = number ρ + 256 ^ 32 * x.1.val + P ^ 10 * x.2.val := by
  rw [build, Equiv.apply_symm_apply]
theorem build_inj : Injective (build big ρ) := fun x y e => by
  have n := (build_val big ρ x).symm.trans ((congrArg (fun ω => (finFunctionFinEquiv ω : ℕ)) e).trans (build_val big ρ y))
  have a := congrArg (· % P ^ 10) n
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (part_lt big ρ x), Nat.mod_eq_of_lt (part_lt big ρ y)] at a
  have b : P ^ 10 * x.2.val = P ^ 10 * y.2.val := by omega
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel a)))
    (Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos P) _) b))
theorem build_onto (ω : Fin 12 → Fin P) : bytes (low P ω) = ρ ↔ ω ∈ Set.range (build big ρ) := by
  rw [bytes_iff]
  constructor
  · intro h
    have lt := low_lt P ω
    have d := Nat.mod_add_div (low P ω) (256 ^ 32)
    have w := Nat.mod_add_div (finFunctionFinEquiv ω : ℕ) (P ^ 10)
    rw [h] at d; rw [whole] at w
    refine ⟨(⟨low P ω / 256 ^ 32, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm]; omega))⟩,
      ⟨(finFunctionFinEquiv ω : ℕ) / P ^ 10, Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact Fin.is_lt _)⟩),
      finFunctionFinEquiv.injective (Fin.ext ((build_val ..).trans ?_))⟩
    show number ρ + 256 ^ 32 * (low P ω / 256 ^ 32) + P ^ 10 * ((finFunctionFinEquiv ω : ℕ) / P ^ 10) = _
    rw [d, w]
  · rintro ⟨x, rfl⟩
    rw [← whole, build_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (part_lt big ρ x), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (val_lt ρ)]
omit big
variable (P) in
def coinAt : Coin (Fin 12 → Fin P) := ⟨unif _, fun ω => bytes (low P ω), fun ω => bytes (∑ k, ω k * P ^ k.val)⟩
theorem codeAt (big : 256 ^ 32 ≤ P ^ 10) (ρ : Key) : (coinAt P).given ρ = (unif (Draws P ρ)).map (build big ρ) :=
  given_unif _ _ (build_inj big ρ) (build_onto big ρ)
theorem build_eq (big : 256 ^ 32 ≤ P ^ 10) (ρ : Key) (x : Draws P ρ) :
    build big ρ x = digits P (number ρ + 256 ^ 32 * x.1.val + P ^ 10 * x.2.val) :=
  funext fun _ => Fin.ext (finFunctionFinEquiv_symm_apply_val ..)
theorem drawnAt (big : 256 ^ 32 ≤ P ^ 10) (ρ : Key) : (coinAt P).given ρ = (unif (Fin ((P ^ 10 - 1 - number ρ) / 256 ^ 32 + 1) × Fin (P ^ 2))).map
    fun x => digits P (number ρ + 256 ^ 32 * x.1.val + P ^ 10 * x.2.val) := (codeAt big ρ).trans (congrArg (PMF.map · _) (funext (build_eq big ρ)))
attribute [local irreducible] number in
theorem drawn : Drawn := fun ρ =>
  (congrArg (·.given ρ) (show specified = coinAt 16476570255361 from rfl)).trans (drawnAt (by norm_num) ρ)
theorem atSpecified : Specified := fun count E F T N C ε M tn most few pos right blind =>
  ⟨fun A qH b => (unforgeable count E F T N C ε _ specified A qH M tn most few pos right blind b).trans (add_le_add near le_rfl),
    fun B q d h caps sends => (quantumUnforgeable count E F T N C ε _ specified B q d h M tn most few pos right blind caps sends).trans
      (add_le_add near le_rfl)⟩
end Graupel.IdealKeygen.Written
