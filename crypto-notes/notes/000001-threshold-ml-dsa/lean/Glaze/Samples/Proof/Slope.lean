import Glaze.Samples.Statement

/-! # The form of the key, and the heavy slope

The ends of a line give a distance `D` and a rise `E`, and the digits of the line agree modulo `D / gcd(E, D)`. For two slopes the
cross product of rises and distances is a nonzero multiple of both greatest common divisors, and it is under `D + D'`. -/

noncomputable section

namespace Glaze.Samples

open Finset
open scoped Classical

theorem dig_mem (δ : Digit) : -1024 ≤ dig δ ∧ dig δ < 1024 := by
  unfold dig; have := δ.2; omega

theorem dig_injective : Function.Injective dig := fun a b h => Fin.ext (by unfold dig at h; omega)

theorem eq_zero_of_cast {p : ℕ} {x : ℤ} (h : (x : ZMod p) = 0) (hx : |x| < p) : x = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).1 h) hx

theorem keyClaim : KeyClaim := by
  intro p ce cm os w₀ x lk lt sh δ hce h1 h2
  have h : (dig δ * cm - lk + sh) % (p * ce) ≡ dig δ * x + lt + sh + ce * (dig δ * w₀) [ZMOD p * ce] := by
    refine (Int.mod_modEq _ _).trans ?_
    have := ((h1.mul_left (dig δ)).sub h2).add_right (dig δ * os + sh)
    convert this using 1 <;> ring
  obtain ⟨k, hk⟩ := h.symm.dvd
  have e : (dig δ * cm - lk + sh) % (p * ce) = dig δ * x + lt + sh + ce * (dig δ * w₀ + p * k) := by linear_combination hk
  have fl : ⌊(dig δ : ℝ) * (x / ce) + (lt + sh) / ce⌋ = (dig δ * x + lt + sh) / ce := by
    rw [show (dig δ : ℝ) * (x / ce) + (lt + sh) / ce = ((dig δ * x + lt + sh : ℤ) : ℝ) / ce by push_cast; ring,
      Int.floor_div_cast_of_nonneg hce.le, Int.floor_intCast]
  rw [e, Int.add_mul_ediv_left _ _ hce.ne', Place.key, fl]
  push_cast
  rw [ZMod.natCast_self]
  ring

theorem floor_gap (f θ : ℝ) (x y : ℤ) : |((⌊x * f + θ⌋ - ⌊y * f + θ⌋ : ℤ) : ℝ) - f * ((x - y : ℤ) : ℝ)| < 1 := by
  have := Int.floor_le (x * f + θ)
  have := Int.lt_floor_add_one (x * f + θ)
  have := Int.floor_le (y * f + θ)
  have := Int.lt_floor_add_one (y * f + θ)
  push_cast
  rw [abs_lt]
  constructor <;> linarith

/-- The place with the nearest integer to `f` moved into `w₀`. -/
def Place.centred {p : ℕ} (a : Place p) : Place p := ⟨a.w₀ + (round a.f : ℤ), a.f - round a.f⟩

theorem Place.key_centred {p : ℕ} (a : Place p) (θ : ℝ) (δ : Digit) : a.centred.key θ δ = a.key θ δ := by
  simp only [Place.key, Place.centred]
  rw [show (dig δ : ℝ) * a.f + θ = dig δ * (a.f - round a.f) + θ + ((dig δ * round a.f : ℤ) : ℝ) by push_cast; ring,
    Int.floor_add_intCast]
  push_cast
  ring

/-- The ends of a line of two digits or more. -/
theorem ends {p : ℕ} (hp : 2 ^ 22 < p) (a : Place p) (hf : |a.f| ≤ 1 / 2) {θ : ℝ} {σ : ZMod p} {L : Finset Digit}
    (h : a.Line θ σ L) (h2 : 2 ≤ L.card) :
    ∃ D E g : ℤ, 0 < D ∧ D ≤ 2047 ∧ |(E : ℝ) - a.f * D| < 1 ∧ (E : ZMod p) = (σ - a.w₀) * D ∧ 0 < g ∧ g ∣ D ∧ g ∣ E ∧
      (L.card : ℤ) - 1 ≤ g := by
  obtain ⟨k, hk⟩ := h
  have ne : L.Nonempty := card_pos.1 (by omega)
  set lo := L.min' ne
  set hi := L.max' ne
  have hlo : lo ∈ L := min'_mem _ _
  have hhi : hi ∈ L := max'_mem _ _
  have lt : lo < hi := min'_lt_max'_of_card _ (by omega)
  set ε : Digit → ℤ := fun δ => ⌊dig δ * a.f + θ⌋ with hε
  have slope : ∀ δ ∈ L, ((ε δ - ε lo : ℤ) : ZMod p) = (σ - a.w₀) * ((dig δ - dig lo : ℤ) : ZMod p) := fun δ hδ => by
    have e1 := hk δ hδ
    have e2 := hk lo hlo
    simp only [Place.key] at e1 e2
    push_cast
    linear_combination e1 - e2
  have range : ∀ δ ∈ L, 0 ≤ dig δ - dig lo ∧ dig δ - dig lo ≤ dig hi - dig lo := fun δ hδ => by
    have e1 : lo ≤ δ := min'_le _ _ hδ
    have e2 : δ ≤ hi := le_max' _ _ hδ
    rw [Fin.le_def] at e1 e2
    unfold dig; omega
  have hD : 0 < dig hi - dig lo ∧ dig hi - dig lo ≤ 2047 := by
    rw [Fin.lt_def] at lt
    have := hi.2
    unfold dig; omega
  have small : ∀ δ ∈ L, |ε δ - ε lo| ≤ 1024 := fun δ hδ => by
    have e1 := abs_lt.1 (floor_gap a.f θ (dig δ) (dig lo))
    have e2 : (0 : ℝ) ≤ ((dig δ - dig lo : ℤ) : ℝ) := by exact_mod_cast (range δ hδ).1
    have e3 : ((dig δ - dig lo : ℤ) : ℝ) ≤ 2047 := by exact_mod_cast (range δ hδ).2.trans hD.2
    have e4 := abs_le.1 hf
    have e5 : ((ε δ - ε lo : ℤ) : ℝ) < 1025 ∧ (-1025 : ℝ) < ((ε δ - ε lo : ℤ) : ℝ) := by
      constructor <;> nlinarith [e1.1, e1.2]
    have e6 : ε δ - ε lo < 1025 := by exact_mod_cast e5.1
    have e7 : -1025 < ε δ - ε lo := by exact_mod_cast e5.2
    rw [abs_le]; omega
  set D := dig hi - dig lo
  set E := ε hi - ε lo
  have cross : ∀ δ ∈ L, (ε δ - ε lo) * D = E * (dig δ - dig lo) := fun δ hδ => by
    refine sub_eq_zero.1 (eq_zero_of_cast (p := p) ?_ ?_)
    · rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, slope δ hδ, slope hi hhi]; ring
    · have e1 := abs_le.1 (small δ hδ)
      have e2 := abs_le.1 (small hi hhi)
      have e3 := range δ hδ
      have e4 : (2 : ℤ) ^ 22 < p := by exact_mod_cast hp
      rw [abs_lt]
      constructor <;> nlinarith [hD.1, hD.2]
  have hg : 0 < (Int.gcd E D : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hD.1.ne'
  obtain ⟨u, q, huq, hu, hq⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_right E hD.1.ne')
  refine ⟨D, E, Int.gcd E D, hD.1, hD.2, floor_gap a.f θ _ _, slope hi hhi, hg, Int.gcd_dvd_right _ _, Int.gcd_dvd_left _ _, ?_⟩
  obtain ⟨g, hgd⟩ : ∃ g : ℤ, g = (Int.gcd E D : ℕ) := ⟨_, rfl⟩
  rw [← hgd] at hu hq hg ⊢
  have hq0 : 0 < q := by
    by_contra hn
    nlinarith [hD.1]
  have dvd : ∀ δ ∈ L, q ∣ dig δ - dig lo := fun δ hδ => by
    have e := cross δ hδ
    rw [hu, hq] at e
    have : q ∣ u * (dig δ - dig lo) := ⟨ε δ - ε lo, mul_right_cancel₀ hg.ne' (by linear_combination -e)⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this (by rwa [Int.gcd_comm])
  have : L.card ≤ (Icc 0 g).card := by
    refine card_le_card_of_injOn (fun δ => (dig δ - dig lo) / q) (fun δ hδ => ?_) fun δ hδ δ' hδ' e => ?_
    · have := range δ hδ
      rw [mem_coe, mem_Icc]
      exact ⟨Int.ediv_nonneg this.1 hq0.le, Int.ediv_le_of_le_mul hq0 (by rw [mul_comm, ← hq]; exact this.2)⟩
    · have e1 := Int.mul_ediv_cancel' (dvd δ hδ)
      have e2 := Int.mul_ediv_cancel' (dvd δ' hδ')
      simp only at e
      rw [e] at e1
      exact dig_injective (by omega)
  rw [Int.card_Icc] at this
  omega

theorem two_slopes {p : ℕ} (hpr : p.Prime) (hp : 2 ^ 22 < p) (a : Place p) {θ θ' : ℝ} {σ σ' : ZMod p} {L L' : Finset Digit}
    (ne : σ ≠ σ') (h : a.Line θ σ L) (h' : a.Line θ' σ' L') : ((L.card : ℤ) - 1) * (L'.card - 1) < 4094 := by
  have c : L.card ≤ 2048 := (card_le_univ L).trans_eq (Fintype.card_fin _)
  have c' : L'.card ≤ 2048 := (card_le_univ L').trans_eq (Fintype.card_fin _)
  by_cases h2 : 2 ≤ L.card ∧ 2 ≤ L'.card
  · have := Fact.mk hpr
    have hf : |a.centred.f| ≤ 1 / 2 := abs_sub_round a.f
    obtain ⟨D, E, g, d0, d1, e, s, g0, gD, gE, hg⟩ := ends hp a.centred hf (θ := θ) (σ := σ) (L := L)
      (by simpa only [Place.Line, Place.key_centred] using h) h2.1
    obtain ⟨D', E', g', d0', d1', e', s', g0', gD', gE', hg'⟩ := ends hp a.centred hf (θ := θ') (σ := σ') (L := L')
      (by simpa only [Place.Line, Place.key_centred] using h') h2.2
    have hp' : (2 : ℤ) ^ 22 < p := by exact_mod_cast hp
    have unit : ∀ x : ℤ, 0 < x → x ≤ 2047 → (x : ZMod p) ≠ 0 := fun x h0 h1 hx =>
      h0.ne' (eq_zero_of_cast hx (by rw [abs_of_pos h0]; omega))
    have nz : E * D' - E' * D ≠ 0 := fun z => by
      have : ((E * D' - E' * D : ℤ) : ZMod p) = (σ - σ') * (D * D') := by push_cast; rw [s, s']; ring
      rw [z, Int.cast_zero] at this
      exact mul_ne_zero (sub_ne_zero.2 ne) (mul_ne_zero (unit D d0 d1) (unit D' d0' d1')) this.symm
    have dv : g * g' ∣ E * D' - E' * D := dvd_sub (mul_dvd_mul gE gD') (by rw [mul_comm g]; exact mul_dvd_mul gE' gD)
    have le : g * g' ≤ |E * D' - E' * D| := Int.le_of_dvd (abs_pos.2 nz) ((dvd_abs _ _).2 dv)
    have lt : |E * D' - E' * D| < 4094 := by
      have r0 : (0 : ℝ) < D := by exact_mod_cast d0
      have r1 : (D : ℝ) ≤ 2047 := by exact_mod_cast d1
      have r0' : (0 : ℝ) < D' := by exact_mod_cast d0'
      have r1' : (D' : ℝ) ≤ 2047 := by exact_mod_cast d1'
      have e := abs_lt.1 e
      have e' := abs_lt.1 e'
      have : |(E * D' - E' * D : ℝ)| < 4094 := by
        rw [abs_lt]
        constructor <;> nlinarith [e.1, e.2, e'.1, e'.2]
      exact_mod_cast this
    have l1 : (1 : ℤ) ≤ (L.card : ℤ) - 1 := by omega
    have l2 : (1 : ℤ) ≤ (L'.card : ℤ) - 1 := by omega
    nlinarith
  · rcases (by omega : L.card = 0 ∨ L.card = 1 ∨ L'.card = 0 ∨ L'.card = 1) with z | z | z | z <;> rw [z] <;> push_cast <;> omega

theorem value_unique {p : ℕ} (hpr : p.Prime) (hp : 2 ^ 22 < p) (a : Place p) {w w' : ZMod p} (h : a.Value w)
    (h' : a.Value w') : w = w' := by
  by_contra ne
  obtain ⟨θ, L, h, c⟩ := h
  obtain ⟨θ', L', h', c'⟩ := h'
  have := two_slopes hpr hp a ne h h'
  have l1 : (64 : ℤ) ≤ (L.card : ℤ) - 1 := by omega
  have l2 : (64 : ℤ) ≤ (L'.card : ℤ) - 1 := by omega
  nlinarith

theorem slopeClaim : SlopeClaim := fun _ hpr hp a =>
  ⟨fun _ _ _ _ _ _ ne h h' => two_slopes hpr hp a ne h h', fun _ _ => value_unique hpr hp a⟩

end Glaze.Samples

end
