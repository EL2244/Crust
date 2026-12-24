import Graupel.Proof.Rejection.AdAsmBase
import Graupel.Proof.Rejection.LSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.Asm
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St init Tame QQ NQ ell)
open Mldsa.LawG.Ad.Asm (Calc one_le_div_pow young young_ell)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  {Y : Layout ι J} {A : Acts Y V}

structure Prim (ρ ω eb : ℝ) (A : Acts Y V) (Wf : J → V → (ι → ℝ) → ℝ) : Prop where
  ell_pos : ∀ s, 0 < ell ρ A s
  pa : ∀ (G : (ι → ℝ) → ℝ) (q : ℕ) (N : ℝ), Tame G → 1 ≤ q →
    ∫ y, G y ^ (2 * q) ∂(gaussian ι) ≤ N ^ (2 * q) →
    Ad.Pot A (fun s => ell ρ A s * NP ρ A Wf q G s) (ω ^ (2 * q) * N ^ (2 * q))
  pb : ∀ θ : ℕ, Ad.Pot A (fun s => (ell ρ A s)⁻¹ ^ θ) (eb ^ (θ * (θ + 1) / 2))
  pc : ∀ (G : (ι → ℝ) → ℝ) (q : ℕ) (N : ℝ), Tame G → 1 ≤ q →
    ∫ y, G y ^ (2 * q) ∂(gaussian ι) ≤ N ^ (2 * q) → Ad.Pot A (NQ Y q G) (N ^ (2 * q))
  jen : ∀ (G : (ι → ℝ) → ℝ) (q : ℕ), Tame G → 1 ≤ q → ∀ s, 0 ≤ NP ρ A Wf q G s ∧
    0 ≤ NQ Y q G s ∧ PP ρ A Wf G s ^ (2 * q) ≤ NP ρ A Wf q G s ∧
    QQ Y G s ^ (2 * q) ≤ NQ Y q G s

lemma prim_of (hPr : SpecPrim ι J V) (K : Calc A) {ρ β ω1 ω eb : ℝ} {Wf : J → V → (ι → ℝ) → ℝ}
    (hB : Fam ρ A Wf)
    (hβ0 : 0 ≤ β) (hβ : ∀ j b, normSq (A.vt ρ j b) ≤ β) (h1 : 1 ≤ ω1)
    (hW : ∀ j b, ∫ y, Wf j b y ^ 2 ∂(gaussian ι) ≤ ω1 ^ 2)
    (hω : ω1 ^ Fintype.card J ≤ ω) (heb : Real.exp (Fintype.card J * β) ≤ eb) :
    Prim ρ ω eb A Wf := by
  obtain ⟨b1, b2, b3⟩ := hPr Y ρ β ω1 A Wf hB hβ h1 hW
  have hl : ∀ s, 0 < ell ρ A s := fun s => Real.exp_pos _
  refine ⟨hl, fun G q N hG hq hN => ?_, fun θ => ?_, fun G q N hG hq hN => ?_,
    fun G q hG hq => (b3 G q hG hq).2.2.2.2.1⟩
  · obtain ⟨c1, -, c3, -, c5, -⟩ := b3 G q hG hq
    refine K.pot_of (one_le_pow₀ h1) c1 (fun s => mul_nonneg (hl s).le (c5 s).1) ?_
    have h0 : 0 ≤ ∫ y, G y ^ (2 * q) ∂(gaussian ι) := c3 ▸ (c5 _).1
    simp only [b2, c3, one_mul]
    rw [← pow_mul, mul_comm (2 * q), pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hω _) hN h0
      (pow_nonneg (le_trans (by positivity) hω) _)
  · refine K.pot_of (Real.one_le_exp (by positivity)) (b1 θ)
      (fun s => pow_nonneg (inv_nonneg.2 (hl s).le) _) ?_
    simp only [b2, inv_one, one_pow, mul_one]
    obtain ⟨m, hm⟩ : 2 ∣ θ * (θ + 1) := (Nat.even_mul_succ_self θ).two_dvd
    have hm' : (θ : ℝ) * (θ + 1) = 2 * m := by exact_mod_cast hm
    rw [hm, Nat.mul_div_cancel_left _ (by norm_num), hm', ← Real.exp_nat_mul]
    calc _ = Real.exp (Fintype.card J * β) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le heb _
  · obtain ⟨-, c2, -, c4, c5, -⟩ := b3 G q hG hq
    exact ⟨_, c2, fun s => (c5 s).2.1, fun s => le_rfl, c4 ▸ hN⟩

variable {P : Type} [Fintype P]

def Sh (ρ : ℝ) (A : Acts Y V) (Wf : J → V → (ι → ℝ) → ℝ) (G : P → (ι → ℝ) → ℝ) (t : P → ℝ) (W : ℝ) (s : St ι J V) :
    Prop :=
  1 ≤ W * ell ρ A s ∧ ∀ π, |PP ρ A Wf (G π) s| ≤ t π ∧ |QQ Y (G π) s| ≤ t π

section
variable (K : Calc A) {ρ ω eb : ℝ} {Wf : J → V → (ι → ℝ) → ℝ} (R : Prim ρ ω eb A Wf) {G : P → (ι → ℝ) → ℝ}
  {q : P → ℕ} {N t : P → ℝ} {W δ : ℝ} {θ : ℕ} (hG : ∀ π, Tame (G π)) (hq : ∀ π, 1 ≤ q π)
  (hN : ∀ π, ∫ y, G π y ^ (2 * q π) ∂(gaussian ι) ≤ N π ^ (2 * q π)) (ht : ∀ π, 0 < t π) (hW : 1 ≤ W)
  (heb : 0 ≤ eb)
  (hδ : eb ^ (θ * (θ + 1) / 2) / W ^ θ + ∑ π, (W * ω ^ (2 * q π) + 1) * (N π / t π) ^ (2 * q π) ≤ δ)
include K R hG hq hN ht hW heb hδ

open Classical in
lemma pot_ind : Ad.Pot A (fun s => if Sh ρ A Wf G t W s then 0 else 1) δ := by
  have hW0 : 0 < W := by linarith
  have p1 := K.psmul _ _ (1 / W ^ θ) (by positivity) (R.pb θ)
  have p2 := K.psum univ (fun π s => W / t π ^ (2 * q π) * (ell ρ A s * NP ρ A Wf (q π) (G π) s) +
      1 / t π ^ (2 * q π) * NQ Y (q π) (G π) s) _ fun π _ =>
    K.padd _ _ _ _
      (K.psmul _ _ (W / t π ^ (2 * q π)) (by have := ht π; positivity)
        (R.pa (G π) (q π) (N π) (hG π) (hq π) (hN π)))
      (K.psmul _ _ (1 / t π ^ (2 * q π)) (by have := ht π; positivity)
        (R.pc (G π) (q π) (N π) (hG π) (hq π) (hN π)))
  refine K.pmono _ _ _ _ (fun s => ?_) (le_trans (le_of_eq ?_) hδ) (K.padd _ _ _ _ p1 p2)
  · have hl := R.ell_pos s
    have n1 : 0 ≤ 1 / W ^ θ * (ell ρ A s)⁻¹ ^ θ := by positivity
    have n2 : ∀ π ∈ (univ : Finset P), 0 ≤
        W / t π ^ (2 * q π) * (ell ρ A s * NP ρ A Wf (q π) (G π) s) +
          1 / t π ^ (2 * q π) * NQ Y (q π) (G π) s := fun π _ => by
      obtain ⟨j1, j2, -⟩ := R.jen (G π) (q π) (hG π) (hq π) s
      have := ht π
      positivity
    have n3 := sum_nonneg n2
    split
    · linarith
    · rename_i h
      by_cases hl1 : 1 ≤ W * ell ρ A s
      · have : ∃ π, ¬ (|PP ρ A Wf (G π) s| ≤ t π ∧ |QQ Y (G π) s| ≤ t π) := by
          by_contra hc
          exact h ⟨hl1, fun π => not_not.1 fun hh => hc ⟨π, hh⟩⟩
        obtain ⟨π, hπ⟩ := this
        obtain ⟨j1, j2, j3, j4⟩ := R.jen (G π) (q π) (hG π) (hq π) s
        have tp := ht π
        have s1 := single_le_sum n2 (mem_univ π)
        have a1 : 0 ≤ W / t π ^ (2 * q π) * (ell ρ A s * NP ρ A Wf (q π) (G π) s) := by positivity
        have a2 : 0 ≤ 1 / t π ^ (2 * q π) * NQ Y (q π) (G π) s := by positivity
        rcases not_and_or.1 hπ with h' | h'
        · have b1 := one_le_div_pow tp (not_le.1 h') j3
          have b2 : NP ρ A Wf (q π) (G π) s / t π ^ (2 * q π) ≤
              W / t π ^ (2 * q π) * (ell ρ A s * NP ρ A Wf (q π) (G π) s) := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          linarith
        · have b1 := one_le_div_pow tp (not_le.1 h') j4
          rw [div_eq_inv_mul, ← one_div] at b1
          linarith
      · have : 1 ≤ 1 / W ^ θ * (ell ρ A s)⁻¹ ^ θ := by
          rw [one_div, ← inv_pow, ← mul_pow, ← mul_inv]
          exact one_le_pow₀ ((one_le_inv₀ (by positivity)).2 (not_le.1 hl1).le)
        linarith
  · congr 1
    · ring
    · refine sum_congr rfl fun π _ => ?_
      rw [div_pow]; ring

omit K R hG hq hN in
lemma term_le (π : P) : W * ω ^ (2 * q π) * (N π / t π) ^ (2 * q π) ≤ δ ∧
    (N π / t π) ^ (2 * q π) ≤ δ := by
  have hW0 : 0 < W := by linarith
  have e : ∀ (x : ℝ) (k : ℕ), 0 ≤ x ^ (2 * k) := fun x k => (even_two_mul k).pow_nonneg x
  have n2 : ∀ π ∈ (univ : Finset P), 0 ≤ (W * ω ^ (2 * q π) + 1) * (N π / t π) ^ (2 * q π) :=
    fun π _ => mul_nonneg (by have := e ω (q π); positivity) (e _ _)
  have s1 := single_le_sum n2 (mem_univ π)
  have n1 : 0 ≤ eb ^ (θ * (θ + 1) / 2) / W ^ θ := by positivity
  have n3 := e (N π / t π) (q π)
  have n4 := mul_nonneg (mul_nonneg hW0.le (e ω (q π))) n3
  constructor <;> nlinarith

open Classical in
lemma pot_cutQ {Q : St ι J V → ℝ} (hQ : ∀ s, Q s = 1 + ∑ π, QQ Y (G π) s) :
    Ad.Pot A (fun s => if Sh ρ A Wf G t W s then 0 else Q s) ((1 + 2 * ∑ π, t π) * δ) := by
  have hτ : 0 ≤ ∑ π, t π := sum_nonneg fun π _ => (ht π).le
  have p1 := K.psmul _ _ (1 + ∑ π, t π) (by positivity) (pot_ind K R hG hq hN ht hW heb hδ)
  have p2 := K.psum univ (fun π s => 1 / t π ^ (2 * q π - 1) * NQ Y (q π) (G π) s) _ fun π _ =>
    K.psmul _ _ (1 / t π ^ (2 * q π - 1)) (by have := ht π; positivity)
      (R.pc (G π) (q π) (N π) (hG π) (hq π) (hN π))
  refine K.pmono _ _ _ _ (fun s => ?_) ?_ (K.padd _ _ _ _ p1 p2)
  · split
    · have := sum_nonneg fun π (_ : π ∈ univ) => mul_nonneg
        (by have := ht π; positivity : 0 ≤ 1 / t π ^ (2 * q π - 1))
        (R.jen (G π) (q π) (hG π) (hq π) s).2.1
      linarith
    · have : ∑ π, QQ Y (G π) s ≤ ∑ π, (t π + 1 / t π ^ (2 * q π - 1) * NQ Y (q π) (G π) s) :=
        sum_le_sum fun π _ => by
          have := young (hq π) (ht π) (R.jen (G π) (q π) (hG π) (hq π) s).2.2.2
          rw [div_eq_inv_mul, ← one_div] at this
          exact (le_abs_self _).trans this
      rw [sum_add_distrib] at this
      rw [hQ]; linarith
  · have : ∑ π, 1 / t π ^ (2 * q π - 1) * N π ^ (2 * q π) ≤ ∑ π, t π * δ := sum_le_sum fun π _ => by
      have tp := ht π
      have e : 1 / t π ^ (2 * q π - 1) * N π ^ (2 * q π) = t π * (N π / t π) ^ (2 * q π) := by
        have : t π ^ (2 * q π) = t π * t π ^ (2 * q π - 1) := by
          rw [← pow_succ']; congr 1; have := hq π; omega
        rw [div_pow, this]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (term_le ht hW heb hδ π).2 tp.le
    rw [← sum_mul] at this
    linarith

open Classical in
lemma pot_cutP {Pf : St ι J V → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ s, Pf s ≤ 1 + μ + ∑ π, PP ρ A Wf (G π) s) :
    Ad.Pot A (fun s => if Sh ρ A Wf G t W s then 0 else Pf s)
      ((1 + μ + 2 * ∑ π, t π) * δ + (∑ π, t π) * (eb ^ ((θ + 1) * (θ + 2) / 2) / W ^ θ)) := by
  have hW0 : 0 < W := by linarith
  have hτ : 0 ≤ ∑ π, t π := sum_nonneg fun π _ => (ht π).le
  have p1 := K.psmul _ _ (1 + μ + ∑ π, t π) (by positivity) (pot_ind K R hG hq hN ht hW heb hδ)
  have p2 := K.psum univ
    (fun π s => W / t π ^ (2 * q π - 1) * (ell ρ A s * NP ρ A Wf (q π) (G π) s)) _ fun π _ =>
    K.psmul _ _ (W / t π ^ (2 * q π - 1)) (by have := ht π; positivity)
      (R.pa (G π) (q π) (N π) (hG π) (hq π) (hN π))
  have p3 := K.psmul _ _ ((∑ π, t π) / W ^ θ) (by positivity) (R.pb (θ + 1))
  refine K.pmono _ _ _ _ (fun s => ?_) ?_ (K.padd _ _ _ _ (K.padd _ _ _ _ p1 p2) p3)
  · have hl := R.ell_pos s
    split
    · have := sum_nonneg fun π (_ : π ∈ univ) => mul_nonneg
        (by have := ht π; positivity : 0 ≤ W / t π ^ (2 * q π - 1))
        (mul_nonneg hl.le (R.jen (G π) (q π) (hG π) (hq π) s).1)
      have : 0 ≤ (∑ π, t π) / W ^ θ * (ell ρ A s)⁻¹ ^ (θ + 1) := by positivity
      linarith
    · have : ∑ π, PP ρ A Wf (G π) s ≤ ∑ π, (t π +
          W / t π ^ (2 * q π - 1) * (ell ρ A s * NP ρ A Wf (q π) (G π) s) +
          t π / W ^ θ * (ell ρ A s)⁻¹ ^ (θ + 1)) := sum_le_sum fun π _ =>
        (le_abs_self _).trans
          (young_ell (hq π) (ht π) (R.jen (G π) (q π) (hG π) (hq π) s).2.2.1 hl hW)
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_div] at this
      have := hP s
      linarith
  · have : ∑ π, W / t π ^ (2 * q π - 1) * (ω ^ (2 * q π) * N π ^ (2 * q π)) ≤ ∑ π, t π * δ :=
      sum_le_sum fun π _ => by
        have tp := ht π
        have e : W / t π ^ (2 * q π - 1) * (ω ^ (2 * q π) * N π ^ (2 * q π)) =
            t π * (W * ω ^ (2 * q π) * (N π / t π) ^ (2 * q π)) := by
          have : t π ^ (2 * q π) = t π * t π ^ (2 * q π - 1) := by
            rw [← pow_succ']; congr 1; have := hq π; omega
          rw [div_pow, this]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (term_le ht hW heb hδ π).1 tp.le
    rw [← sum_mul] at this
    have e : (∑ π, t π) / W ^ θ * eb ^ ((θ + 1) * (θ + 1 + 1) / 2) =
        (∑ π, t π) * (eb ^ ((θ + 1) * (θ + 2) / 2) / W ^ θ) := by ring
    linarith

end

end Mldsa.LawG.Lb.Asm
