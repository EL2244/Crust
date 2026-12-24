import Graupel.Proof.Rejection.AdPot
import Graupel.Proof.Rejection.LSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep)
open Mldsa.LawG.Ad.PotP Mldsa.LawG.Ad.Upd

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} {Y : Layout ι J}

namespace LPotP

variable (A : Tests Y V Λ Ξ)

lemma EstepL_eq (f : St ι J (V × Λ) → ℝ) (s : St ι J (V × Λ)) (j : J) (a : V) :
    EstepL A f s j a = ∑ l, A.P0 j a l * Estep A.act f s j (a, l) := rfl

lemma EstepL_add {f f' : St ι J (V × Λ) → ℝ} {s : St ι J (V × Λ)} {j : J} {a : V}
    (hf : ∀ l, Integrable (fun z => f (accU Y s j (a, l) z)) (gaussian ι))
    (hf' : ∀ l, Integrable (fun z => f' (accU Y s j (a, l) z)) (gaussian ι)) :
    EstepL A (fun s => f s + f' s) s j a = EstepL A f s j a + EstepL A f' s j a := by
  simp only [EstepL_eq, Estep_add A.act (hf _) (hf' _), mul_add, sum_add_distrib]

lemma EstepL_const_mul (f : St ι J (V × Λ) → ℝ) (c : ℝ) (s : St ι J (V × Λ)) (j : J) (a : V) :
    EstepL A (fun s => c * f s) s j a = c * EstepL A f s j a := by
  simp only [EstepL_eq, Estep_const_mul, mul_sum]
  exact sum_congr rfl fun l _ => by ring

lemma lift {σ : ℝ} {f : St ι J (V × Λ) → ℝ} (h0 : ∀ j b l, 0 ≤ A.P0 j b l)
    (h1 : ∀ j b, ∑ l, A.P0 j b l = 1) (hf : Ad.SupG A.act σ f) : SupG A σ f :=
  ⟨hf.meas, hf.int, fun s j a hs => by
    rw [EstepL_eq]
    calc ∑ l, A.P0 j a l * Estep A.act f s j (a, l) ≤ ∑ l, A.P0 j a l * (σ * f s) :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hf.le s j (a, l) hs) (h0 j a l)
      _ = σ * f s := by rw [← sum_mul, h1, one_mul]⟩

lemma liftPot {f : St ι J (V × Λ) → ℝ} {c : ℝ} (h0 : ∀ j b l, 0 ≤ A.P0 j b l)
    (h1 : ∀ j b, ∑ l, A.P0 j b l = 1) (hf : Ad.Pot A.act f c) : Pot A f c := by
  obtain ⟨Λ', a1, a2, a3, a4⟩ := hf
  exact ⟨Λ', lift A h0 h1 a1, a2, a3, a4⟩

lemma sup_const (h1 : ∀ j b, ∑ l, A.P0 j b l = 1) (c : ℝ) : Sup A fun _ : St ι J (V × Λ) => c :=
  ⟨fun _ => measurable_const, fun _ _ _ _ => integrable_const _, fun s j a _ => by
    rw [EstepL_eq]; simp only [Estep_const, ← sum_mul, h1, one_mul]; rfl⟩

lemma supG_add {σ : ℝ} {f f' : St ι J (V × Λ) → ℝ} (hf : SupG A σ f) (hf' : SupG A σ f') :
    SupG A σ fun s => f s + f' s :=
  ⟨fun d => (hf.meas d).add (hf'.meas d), fun s j b hs => (hf.int s j b hs).add (hf'.int s j b hs),
    fun s j a hs => by
      rw [EstepL_add A (fun l => hf.int s j (a, l) hs) (fun l => hf'.int s j (a, l) hs), mul_add]
      exact add_le_add (hf.le s j a hs) (hf'.le s j a hs)⟩

lemma supG_const_mul {σ : ℝ} {f : St ι J (V × Λ) → ℝ} (c : ℝ) (hc : 0 ≤ c) (hf : SupG A σ f) :
    SupG A σ fun s => c * f s :=
  ⟨fun d => (hf.meas d).const_mul _, fun s j b hs => (hf.int s j b hs).const_mul c,
    fun s j a hs => by
      rw [EstepL_const_mul]
      calc c * EstepL A f s j a ≤ c * (σ * f s) := mul_le_mul_of_nonneg_left (hf.le s j a hs) hc
        _ = σ * (c * f s) := by ring⟩

lemma Estep_nused (σ : ℝ) (f : St ι J (V × Λ) → ℝ) (s : St ι J (V × Λ)) (j : J) (hs : s.1 j = none)
    (b : V × Λ) : Estep A.act (fun s => σ ^ nused s.1 * f s) s j b =
      σ ^ (nused s.1 + 1) * Estep A.act f s j b := by
  have e := nused_eq s j hs b
  have h1 := nused_upd s.1 j hs (b, true)
  unfold Estep
  simp only [accU_fst, rejU_fst, e, integral_const_mul, h1]
  ring

lemma supG_nused {σ : ℝ} {f : St ι J (V × Λ) → ℝ} (hσ : 0 ≤ σ) (hf : Sup A f) :
    SupG A σ fun s => σ ^ nused s.1 * f s := by
  refine ⟨fun d => (hf.meas d).const_mul (σ ^ nused d), fun s j b hs => ?_, fun s j a hs => ?_⟩
  · exact (hf.int s j b hs).const_mul (σ ^ nused (Function.update s.1 j (some (b, true))))
  · rw [EstepL_eq]
    simp only [Estep_nused A σ f s j hs]
    have h2 := hf.le s j a hs
    rw [EstepL_eq, one_mul] at h2
    calc ∑ l, A.P0 j a l * (σ ^ (nused s.1 + 1) * Estep A.act f s j (a, l))
        = σ ^ (nused s.1 + 1) * ∑ l, A.P0 j a l * Estep A.act f s j (a, l) := by
          rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
      _ ≤ σ ^ (nused s.1 + 1) * f s := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = σ * (σ ^ nused s.1 * f s) := by ring

lemma pot_const (h1 : ∀ j b, ∑ l, A.P0 j b l = 1) (c : ℝ) (hc : 0 ≤ c) :
    Pot A (fun _ : St ι J (V × Λ) => c) c :=
  ⟨fun _ => c, sup_const A h1 c, fun _ => hc, fun _ => le_rfl, le_rfl⟩

lemma pot_add {f f' : St ι J (V × Λ) → ℝ} {c c' : ℝ} (hf : Pot A f c) (hf' : Pot A f' c') :
    Pot A (fun s => f s + f' s) (c + c') := by
  obtain ⟨Λ', h1, h2, h3, h4⟩ := hf
  obtain ⟨Λ'', h1', h2', h3', h4'⟩ := hf'
  exact ⟨fun s => Λ' s + Λ'' s, supG_add A h1 h1', fun s => add_nonneg (h2 s) (h2' s),
    fun s => add_le_add (h3 s) (h3' s), add_le_add h4 h4'⟩

lemma pot_const_mul {f : St ι J (V × Λ) → ℝ} {c : ℝ} (k : ℝ) (hk : 0 ≤ k) (hf : Pot A f c) :
    Pot A (fun s => k * f s) (k * c) := by
  obtain ⟨Λ', h1, h2, h3, h4⟩ := hf
  exact ⟨fun s => k * Λ' s, supG_const_mul A k hk h1, fun s => mul_nonneg hk (h2 s),
    fun s => mul_le_mul_of_nonneg_left (h3 s) hk, mul_le_mul_of_nonneg_left h4 hk⟩

lemma pot_mono {f f' : St ι J (V × Λ) → ℝ} {c c' : ℝ} (hff : ∀ s, f s ≤ f' s) (hc : c' ≤ c)
    (hf' : Pot A f' c') : Pot A f c := by
  obtain ⟨Λ', h1, h2, h3, h4⟩ := hf'
  exact ⟨Λ', h1, h2, fun s => (hff s).trans (h3 s), h4.trans hc⟩

lemma sup_incr (X Λ' : St ι J (V × Λ) → ℝ) (h1 : ∀ j b, ∑ l, A.P0 j b l = 1)
    (hXm : ∀ d, Measurable fun y => X (d, y))
    (hXi : ∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (gaussian ι)) (hΛ : Sup A Λ')
    (hinc : ∀ s j a, s.1 j = none → EstepL A X s j a ≤ X s + Λ' s) :
    Sup A fun s => X s + nfree s.1 * Λ' s := by
  refine ⟨fun d => (hXm d).add ((hΛ.meas d).const_mul ((nfree d : ℕ) : ℝ)), fun s j b hs => ?_,
    fun s j a hs => ?_⟩
  · exact (hXi s j b hs).add ((hΛ.int s j b hs).const_mul
      ((nfree (Function.update s.1 j (some (b, true))) : ℕ) : ℝ))
  · have hm : ∀ l, Integrable (fun z => (nfree (accU Y s j (a, l) z).1 : ℝ) * Λ' (accU Y s j (a, l) z))
        (gaussian ι) := fun l =>
      (hΛ.int s j (a, l) hs).const_mul ((nfree (Function.update s.1 j (some ((a, l), true))) : ℕ) : ℝ)
    rw [EstepL_add A (fun l => hXi s j (a, l) hs) hm]
    have hE : ∀ l, Estep A.act (fun s => (nfree s.1 : ℝ) * Λ' s) s j (a, l) =
        ((nfree s.1 : ℝ) - 1) * Estep A.act Λ' s j (a, l) := fun l => by
      have e := nfree_eq s j hs (a, l)
      have h1' := nfree_upd s.1 j hs ((a, l), true)
      have h4 : ((nfree (Function.update s.1 j (some ((a, l), true))) : ℕ) : ℝ) = (nfree s.1 : ℝ) - 1 := by
        rw [← h1']; push_cast; ring
      unfold Estep
      simp only [accU_fst, rejU_fst, e, integral_const_mul, h4]
      ring
    have e2 : EstepL A (fun s => (nfree s.1 : ℝ) * Λ' s) s j a = ((nfree s.1 : ℝ) - 1) * EstepL A Λ' s j a := by
      rw [EstepL_eq, EstepL_eq, mul_sum]; simp only [hE]; exact sum_congr rfl fun l _ => by ring
    rw [e2, one_mul]
    have h2 := hinc s j a hs
    have h3 := hΛ.le s j a hs
    rw [one_mul] at h3
    have h5 : (1 : ℝ) ≤ nfree s.1 := by
      have : 0 < nfree s.1 := Finset.card_pos.2 ⟨j, by simp [hs]⟩
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ nfree s.1 - 1)]

end LPotP

open Mldsa.LawG.Lb.LPotP in
theorem specPot (Ξ ι J V Λ : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype Λ] :
    SpecPot Ξ ι J V Λ := by
  intro Y A _ _ h0 h1
  exact ⟨fun σ f hf => lift A h0 h1 hf, fun f c hf => liftPot A h0 h1 hf,
    fun σ f f' hf hf' => Lb.LPotP.supG_add A hf hf', fun σ f c hc hf => Lb.LPotP.supG_const_mul A c hc hf,
    fun σ f hσ hf => Lb.LPotP.supG_nused A hσ hf, fun c hc => Lb.LPotP.pot_const A h1 c hc,
    fun f f' c c' hf hf' => Lb.LPotP.pot_add A hf hf', fun f c k hk hf => Lb.LPotP.pot_const_mul A k hk hf,
    fun f f' c c' hff hc hf' => Lb.LPotP.pot_mono A hff hc hf',
    fun X Λ' hXm hXi hΛ _ hinc => Lb.LPotP.sup_incr A X Λ' h1 hXm hXi hΛ hinc⟩

end Mldsa.LawG.Lb
