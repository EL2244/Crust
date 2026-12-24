import LowerBounds.Copies.Proof.FilteredMean
import Mathlib.NumberTheory.Basic
import Mathlib.FieldTheory.Finite.Basic
/-! # The symmetries of the ring

For each exponent but 0, some automorphism negates that coefficient of `c* c`. So a test that respects the automorphisms
leaves its mean at 0. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak Function
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball
variable {τ a u : ℕ}

theorem turn_eq (c : Poly) (k : Fin 256) : turn a u c k = c (spot a u k) ∨ turn a u c k = -c (spot a u k) := by
  unfold turn spot; split_ifs <;> simp

theorem turn_inj (hu : Odd u) : Injective (turn a u) := fun c c' h => funext fun j => by
  obtain ⟨k, rfl⟩ := (spot_bij (a := a) hu).2 j
  have := congrFun h k
  unfold turn at this
  split_ifs at this <;> simpa [spot] using this

theorem turn_mem_ball (hu : Odd u) {c : Poly} (h : c ∈ Ball τ) : turn a u c ∈ Ball τ := by
  rw [mem_ball] at h ⊢
  refine ⟨fun k => by rcases turn_eq (a := a) (u := u) c k with e | e <;> rcases h.1 (spot a u k) with b | b | b <;> simp [e, b], ?_⟩
  rw [← h.2, card_filter, card_filter, ← (spot_bij (a := a) hu).sum_comp fun j => if c j ≠ 0 then 1 else 0]
  exact sum_congr rfl fun k _ => by rcases turn_eq (a := a) (u := u) c k with e | e <;> simp [e]

theorem image_turn (hu : Odd u) {D : Finset Poly} (h : ∀ c ∈ D, turn a u c ∈ D) : D.image (turn a u) = D :=
  eq_of_subset_of_card_le (image_subset_iff.2 h) (card_image_of_injective _ (turn_inj hu)).ge

theorem turn_neg (c : Poly) : turn 256 1 c = -c := funext fun k => by
  have hk := k.2
  have e : (⟨(1 * k + 256) % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256) = k := Fin.ext (by simp only; omega)
  rw [turn, e, if_neg (by omega)]; simp

theorem filtered_of_respects {κ : ℝ} {ν : PMF Poly} {ok : Set Poly} (h : ∃ c ∈ ok, c ∈ ν.support) (hν : Even ν τ)
    (hok : Respects ok) (hκ : 1 ≤ κ * (ν.toOuterMeasure ok).toReal) : Filtered ν (ν.filter ok h) τ κ := by
  have hp : (ν.toOuterMeasure ok).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one ν ok)
  have app : ∀ c, ν.filter ok h c = ok.indicator ν c * (ν.toOuterMeasure ok)⁻¹ := fun c => by
    rw [PMF.filter_apply, PMF.toOuterMeasure_apply]
  set p := (ν.toOuterMeasure ok).toReal with hpd
  have p0 : 0 ≤ p := ENNReal.toReal_nonneg
  have p1 : 0 < p := p0.lt_of_ne fun e => by rw [← e] at hκ; linarith
  have κ0 : 0 < κ := by by_contra hc; nlinarith
  refine ⟨hν.fair, by nlinarith, fun c hc => hν.ball c ((PMF.mem_support_filter_iff h).1 hc).2, fun c => ?_, fun c => ?_,
    fun d hd => ?_⟩
  · rw [app, ENNReal.toReal_mul, ENNReal.toReal_inv, ← hpd, mul_comm]
    refine mul_le_mul (by rw [inv_le_iff_one_le_mul₀ p1]; exact hκ)
      (ENNReal.toReal_mono (ν.apply_ne_top c) (Set.indicator_le_self _ _ c)) ENNReal.toReal_nonneg κ0.le
  · have h1 : ∀ c ∈ ok, -c ∈ ok := fun c hc => turn_neg c ▸ hok 256 1 dvd_rfl odd_one c hc
    have h2 : ν (-c) = ν c := turn_neg c ▸ hν.turn 256 1 c dvd_rfl odd_one
    rw [app, app]
    by_cases hc : c ∈ ok
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (h1 c hc), h2]
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem fun x => hc (neg_neg c ▸ h1 _ x)]
  · obtain ⟨u, hu, ht⟩ := exists_turn hd
    set g : Poly → ℝ := fun c => (ν c * (ν.toOuterMeasure ok)⁻¹).toReal * auto c d with hg
    have e1 : ∑ c ∈ Ball τ, (ν.filter ok h c).toReal * auto c d = ∑ c ∈ (Ball τ).filter (· ∈ ok), g c := by
      rw [sum_filter]
      refine sum_congr rfl fun c _ => ?_
      rw [app]
      by_cases hc : c ∈ ok <;> simp [hc, hg]
    have e2 := image_turn (a := 0) hu (D := (Ball τ).filter (· ∈ ok)) fun c hc =>
      mem_filter.2 ⟨turn_mem_ball hu (mem_filter.1 hc).1, hok 0 u (dvd_zero _) hu c (mem_filter.1 hc).2⟩
    have e3 : ∑ c ∈ (Ball τ).filter (· ∈ ok), g c = ∑ c ∈ (Ball τ).filter (· ∈ ok), -g c := by
      conv_lhs => rw [← e2, sum_image (turn_inj hu).injOn]
      refine sum_congr rfl fun c _ => ?_
      simp only [hg, hν.turn 0 u c (dvd_zero _) hu, ht c]
      push_cast; ring
    rw [sum_neg_distrib] at e3
    rw [e1]; linarith

theorem even_uniform (h : (Ball τ).Nonempty) : Even (PMF.uniformOfFinset (Ball τ) h) τ := by
  have same : ∀ c c' : Poly, (c ∈ Ball τ ↔ c' ∈ Ball τ) →
      PMF.uniformOfFinset (Ball τ) h c = PMF.uniformOfFinset (Ball τ) h c' := fun c c' e => by
    rw [PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply]
    by_cases hc : c ∈ Ball τ
    · rw [if_pos hc, if_pos (e.1 hc)]
    · rw [if_neg hc, if_neg (mt e.2 hc)]
  refine ⟨fun e c => same _ _ (flip_mem_ball_iff e c), fun c hc => (PMF.mem_support_uniformOfFinset_iff h c).1 hc,
    fun a u c _ hu => same _ _ ⟨fun hc => ?_, turn_mem_ball hu⟩⟩
  rw [← image_turn (a := a) hu fun c hc => turn_mem_ball hu hc] at hc
  obtain ⟨c', hc', e⟩ := mem_image.1 hc
  exact turn_inj hu e ▸ hc'

theorem respects_peak (P : ℝ) : Respects (peak P) := fun a u _ hu c hc ζ hζ => by
  have h512 : ∀ x : ℂ, x ^ 256 = -1 → x ^ 512 = 1 := fun x hx => by rw [show 512 = 256 * 2 by norm_num, pow_mul, hx]; norm_num
  obtain ⟨ξ, hξ, hu1⟩ : ∃ ξ : ℂ, ξ ^ 256 = -1 ∧ ξ ^ u = ζ := by
    refine ⟨ζ ^ u ^ 255, by rw [← pow_mul, mul_comm, pow_mul, hζ]; exact (hu.pow).neg_one_pow, ?_⟩
    have h1 : u ^ Nat.totient (2 ^ 9) ≡ 1 [MOD 2 ^ 9] := Nat.ModEq.pow_totient ((Nat.coprime_two_right.2 hu).pow_right 9)
    rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)] at h1
    have h2 : u ^ 256 % 512 = 1 := h1
    rw [← pow_mul, ← pow_succ, pow_eq_pow_mod _ (h512 ζ hζ), h2, pow_one]
  have hn : ‖ξ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) (by norm_num : 256 ≠ 0)).1 (by
    rw [← norm_pow, hξ]; simp)
  have e : (∑ k : Fin 256, (turn a u c k : ℂ) * ζ ^ (k : ℕ)) * ξ ^ a = ∑ j : Fin 256, (c j : ℂ) * ξ ^ (j : ℕ) := by
    rw [sum_mul, ← (spot_bij (a := a) hu).sum_comp fun j => (c j : ℂ) * ξ ^ (j : ℕ)]
    refine sum_congr rfl fun k _ => ?_
    rw [← hu1, mul_assoc, ← pow_mul, ← pow_add, pow_eq_pow_mod _ (h512 ξ hξ), turn, spot]
    split_ifs with hx
    · rw [show (u * k + a) % 512 = (u * k + a) % 256 by omega]; simp
    · rw [show (u * k + a) % 512 = 256 + (u * k + a) % 256 by omega, pow_add, hξ]; simp
  have := hc ξ hξ
  rwa [← e, norm_mul, norm_pow, hn, one_pow, mul_one] at this

/-- The table of cosines on exponents modulo 512. -/
def cz (x : ZMod 512) : ℤ := ShortLived.cosTab x.val

theorem cz_cast (n : ℕ) : ShortLived.cosTab n = cz n := by
  simp only [cz, ShortLived.cosTab, ZMod.val_natCast, Nat.mod_mod]

theorem cz_sym : ∀ x, cz (x + 256) = -cz x ∧ cz (-x) = cz x := by decide +kernel

/-- An automorphism moves each root to another root or to its conjugate. -/
theorem other_root (hu : Odd u) (j : Fin 128) : ∃ j' : Fin 128, ∃ s : ZMod 512, (s = 1 ∨ s = -1) ∧
    (u : ZMod 512) * (2 * j' + 1) = s * (2 * j + 1) := by
  have key : ∀ x : ZMod 512, x.val % 2 = 1 → ∃ j' : Fin 128, x = 2 * j' + 1 ∨ x = -(2 * j' + 1) := by decide +kernel
  have h1 : u ^ Nat.totient (2 ^ 9) ≡ 1 [MOD 2 ^ 9] := Nat.ModEq.pow_totient ((Nat.coprime_two_right.2 hu).pow_right 9)
  rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)] at h1
  have h2 : (u : ZMod 512) ^ 256 = 1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ 512).2 h1
  have h3 : Odd (u ^ 255 * (2 * j + 1)) := hu.pow.mul ⟨j, rfl⟩
  obtain ⟨j', h⟩ := key (u ^ 255 * (2 * j + 1) : ℕ) (by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by norm_num)]; exact Nat.odd_iff.1 h3)
  push_cast at h
  rcases h with h | h
  · exact ⟨j', 1, .inl rfl, by linear_combination (2 * j + 1 : ZMod 512) * h2 - u * h⟩
  · exact ⟨j', -1, .inr rfl, by linear_combination u * h - (2 * j + 1 : ZMod 512) * h2⟩

theorem sum_cz (ha : 256 ∣ a) (hu : Odd u) (c : Poly) {j j' : Fin 128} {s : ZMod 512} (hs : s = 1 ∨ s = -1)
    (h : (u : ZMod 512) * (2 * j' + 1) = s * (2 * j + 1)) {b : ZMod 512} (hb : b = 0 ∨ b = 384) :
    (∑ k : Fin 256, turn a u c k * cz (ix k * (2 * j + 1) + b)).natAbs =
      (∑ k : Fin 256, c k * cz (ix k * (2 * j' + 1) + b)).natAbs := by
  have z : (512 : ZMod 512) = 0 := rfl
  have flip : ∀ (n : ℕ) x, cz (x + 256 * n) = (-1) ^ n * cz x := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, (cz_sym _).1, ih]; ring
  obtain ⟨n, rfl⟩ := ha
  have := sum_turn (a := 256 * n) hu c (fun x => cz (x * (2 * j' + 1) + b)) fun x => by
    rw [← (cz_sym _).1]; exact congrArg cz (by linear_combination (j' : ZMod 512) * z)
  simp only [Int.cast_id] at this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ k : Fin 256, cz ((u * ix k + (256 * n : ℕ)) * (2 * j' + 1) + b) =
      (-1) ^ m * cz (ix k * (2 * j + 1) + b) := by
    rcases hs with rfl | rfl
    · exact ⟨n, fun k => by
        rw [← flip]; exact congrArg cz (by push_cast; linear_combination ix k * h + (n * j' : ZMod 512) * z)⟩
    · rcases hb with rfl | rfl
      · exact ⟨n, fun k => by
          rw [← flip, ← (cz_sym _).2]
          exact congrArg cz (by push_cast; linear_combination -ix k * h - (n * j' + n : ZMod 512) * z)⟩
      · exact ⟨n + 1, fun k => by
          rw [← flip, ← (cz_sym _).2]
          exact congrArg cz (by push_cast; linear_combination -ix k * h - (n * j' + n + 2 : ZMod 512) * z)⟩
  simp only [hm, mul_left_comm _ ((-1 : ℤ) ^ m), ← mul_sum] at this
  rw [← this, Int.natAbs_mul, Int.natAbs_pow]
  simp

theorem respects_lowCharge (P : ℕ) : Respects (lowCharge P) := fun a u ha hu c hc j => by
  obtain ⟨j', s, hs, h⟩ := other_root hu j
  have h1 := sum_cz ha hu c hs h (.inl rfl)
  have h2 := sum_cz ha hu c hs h (.inr rfl)
  have := hc j'
  simp only [ShortLived.charge, ShortLived.re, ShortLived.im, cz_cast, ix, add_zero] at this h1 h2 ⊢
  push_cast at this ⊢
  rwa [h1, h2]

theorem respectsFilters : RespectsFilters :=
  ⟨fun _ _ _ _ h hν hok hκ => filtered_of_respects h hν hok hκ, fun _ h => even_uniform h, respects_peak,
    respects_lowCharge⟩
end LowerBounds.Copies
