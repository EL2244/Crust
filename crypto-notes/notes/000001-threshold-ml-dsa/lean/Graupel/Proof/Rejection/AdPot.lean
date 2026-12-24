import Graupel.Proof.Rejection.AdSpec
import Graupel.Proof.Rejection.AdTameUpd
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

namespace PotP

open Mldsa.LawG.Ad.Upd

lemma accU_fst (s : St ι J V) (j : J) (b : V) (z : ι → ℝ) :
    (accU Y s j b z).1 = Function.update s.1 j (some (b, true)) := rfl
lemma rejU_fst (s : St ι J V) (j : J) (b : V) :
    (rejU s j b).1 = Function.update s.1 j (some (b, false)) := rfl

lemma Estep_add (A : Acts Y V) {f f' : St ι J V → ℝ} {s : St ι J V} {j : J} {b : V}
    (hf : Integrable (fun z => f (accU Y s j b z)) (gaussian ι))
    (hf' : Integrable (fun z => f' (accU Y s j b z)) (gaussian ι)) :
    Estep A (fun s => f s + f' s) s j b = Estep A f s j b + Estep A f' s j b := by
  unfold Estep; rw [integral_add hf hf']; ring

lemma Estep_const_mul (A : Acts Y V) (f : St ι J V → ℝ) (c : ℝ) (s : St ι J V) (j : J) (b : V) :
    Estep A (fun s => c * f s) s j b = c * Estep A f s j b := by
  unfold Estep; rw [integral_const_mul]; ring

lemma Estep_const (A : Acts Y V) (c : ℝ) (s : St ι J V) (j : J) (b : V) :
    Estep A (fun _ => c) s j b = c := by
  unfold Estep; simp; ring

lemma sup_const (A : Acts Y V) (c : ℝ) : Sup A fun _ : St ι J V => c :=
  ⟨fun _ => measurable_const, fun _ _ _ _ => integrable_const _,
    fun s j b _ => by rw [Estep_const, one_mul]⟩

lemma supG_add (A : Acts Y V) {σ : ℝ} {f f' : St ι J V → ℝ} (hf : SupG A σ f) (hf' : SupG A σ f') :
    SupG A σ fun s => f s + f' s :=
  ⟨fun d => (hf.meas d).add (hf'.meas d), fun s j b hs => (hf.int s j b hs).add (hf'.int s j b hs),
    fun s j b hs => by
      rw [Estep_add A (hf.int s j b hs) (hf'.int s j b hs), mul_add]
      exact add_le_add (hf.le s j b hs) (hf'.le s j b hs)⟩

lemma supG_const_mul (A : Acts Y V) {σ : ℝ} {f : St ι J V → ℝ} (c : ℝ) (hc : 0 ≤ c)
    (hf : SupG A σ f) : SupG A σ fun s => c * f s :=
  ⟨fun d => (hf.meas d).const_mul _, fun s j b hs => (hf.int s j b hs).const_mul c,
    fun s j b hs => by
      rw [Estep_const_mul]
      calc c * Estep A f s j b ≤ c * (σ * f s) := mul_le_mul_of_nonneg_left (hf.le s j b hs) hc
        _ = σ * (c * f s) := by ring⟩

lemma nfree_eq (s : St ι J V) (j : J) (hs : s.1 j = none) (b : V) :
    nfree (Function.update s.1 j (some (b, false))) = nfree (Function.update s.1 j (some (b, true))) := by
  have h1 := nfree_upd s.1 j hs (b, true)
  have h2 := nfree_upd s.1 j hs (b, false)
  omega

lemma nused_eq (s : St ι J V) (j : J) (hs : s.1 j = none) (b : V) :
    nused (Function.update s.1 j (some (b, false))) = nused (Function.update s.1 j (some (b, true))) := by
  rw [nused_upd s.1 j hs, nused_upd s.1 j hs]

lemma sup_nfree (A : Acts Y V) {σ : ℝ} {f : St ι J V → ℝ} (hσ : 0 < σ) (hf : SupG A σ f) :
    Sup A fun s => σ ^ nfree s.1 * f s := by
  refine ⟨fun d => (hf.meas d).const_mul (σ ^ nfree d), fun s j b hs => ?_, fun s j b hs => ?_⟩
  · exact (hf.int s j b hs).const_mul (σ ^ nfree (Function.update s.1 j (some (b, true))))
  · have h1 := nfree_upd s.1 j hs (b, true)
    have e := nfree_eq s j hs b
    have hE : Estep A (fun s => σ ^ nfree s.1 * f s) s j b =
        σ ^ nfree (Function.update s.1 j (some (b, true))) * Estep A f s j b := by
      unfold Estep
      simp only [accU_fst, rejU_fst, e, integral_const_mul]
      ring
    rw [hE, one_mul, ← h1, pow_succ]
    have := hf.le s j b hs
    calc σ ^ nfree (Function.update s.1 j (some (b, true))) * Estep A f s j b
        ≤ σ ^ nfree (Function.update s.1 j (some (b, true))) * (σ * f s) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = σ ^ nfree (Function.update s.1 j (some (b, true))) * σ * f s := by ring

lemma supG_nused (A : Acts Y V) {σ : ℝ} {f : St ι J V → ℝ} (hσ : 0 ≤ σ) (hf : Sup A f) :
    SupG A σ fun s => σ ^ nused s.1 * f s := by
  refine ⟨fun d => (hf.meas d).const_mul (σ ^ nused d), fun s j b hs => ?_, fun s j b hs => ?_⟩
  · exact (hf.int s j b hs).const_mul (σ ^ nused (Function.update s.1 j (some (b, true))))
  · have h1 := nused_upd s.1 j hs (b, true)
    have e := nused_eq s j hs b
    have hE : Estep A (fun s => σ ^ nused s.1 * f s) s j b =
        σ ^ nused (Function.update s.1 j (some (b, true))) * Estep A f s j b := by
      unfold Estep
      simp only [accU_fst, rejU_fst, e, integral_const_mul]
      ring
    rw [hE, h1, pow_succ]
    have := hf.le s j b hs
    rw [one_mul] at this
    calc σ ^ nused s.1 * σ * Estep A f s j b ≤ σ ^ nused s.1 * σ * f s :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = σ * (σ ^ nused s.1 * f s) := by ring

lemma pot_const (A : Acts Y V) (c : ℝ) (hc : 0 ≤ c) : Pot A (fun _ : St ι J V => c) c :=
  ⟨fun _ => c, sup_const A c, fun _ => hc, fun _ => le_rfl, le_rfl⟩

lemma pot_add (A : Acts Y V) {f f' : St ι J V → ℝ} {c c' : ℝ} (hf : Pot A f c) (hf' : Pot A f' c') :
    Pot A (fun s => f s + f' s) (c + c') := by
  obtain ⟨Λ, h1, h2, h3, h4⟩ := hf
  obtain ⟨Λ', h1', h2', h3', h4'⟩ := hf'
  exact ⟨fun s => Λ s + Λ' s, supG_add A h1 h1', fun s => add_nonneg (h2 s) (h2' s),
    fun s => add_le_add (h3 s) (h3' s), add_le_add h4 h4'⟩

lemma pot_const_mul (A : Acts Y V) {f : St ι J V → ℝ} {c : ℝ} (k : ℝ) (hk : 0 ≤ k) (hf : Pot A f c) :
    Pot A (fun s => k * f s) (k * c) := by
  obtain ⟨Λ, h1, h2, h3, h4⟩ := hf
  exact ⟨fun s => k * Λ s, supG_const_mul A k hk h1, fun s => mul_nonneg hk (h2 s),
    fun s => mul_le_mul_of_nonneg_left (h3 s) hk, mul_le_mul_of_nonneg_left h4 hk⟩

lemma pot_mono (A : Acts Y V) {f f' : St ι J V → ℝ} {c c' : ℝ} (hff : ∀ s, f s ≤ f' s) (hc : c' ≤ c)
    (hf' : Pot A f' c') : Pot A f c := by
  obtain ⟨Λ, h1, h2, h3, h4⟩ := hf'
  exact ⟨Λ, h1, h2, fun s => (hff s).trans (h3 s), h4.trans hc⟩

lemma pot_sum (A : Acts Y V) {P : Type} (T : Finset P) (f : P → St ι J V → ℝ) (c : P → ℝ)
    (hf : ∀ π ∈ T, Pot A (f π) (c π)) : Pot A (fun s => ∑ π ∈ T, f π s) (∑ π ∈ T, c π) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using pot_const A 0 le_rfl
  | insert a T ha ih =>
    simp only [sum_insert ha]
    exact pot_add A (hf a (mem_insert_self a T)) (ih fun π hπ => hf π (mem_insert_of_mem hπ))

lemma sup_incr (A : Acts Y V) (X Λ : St ι J V → ℝ) (hXm : ∀ d, Measurable fun y => X (d, y))
    (hXi : ∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (gaussian ι)) (hΛ : Sup A Λ)
    (hinc : ∀ s j b, s.1 j = none → Estep A X s j b ≤ X s + Λ s) :
    Sup A fun s => X s + nfree s.1 * Λ s := by
  refine ⟨fun d => (hXm d).add ((hΛ.meas d).const_mul ((nfree d : ℕ) : ℝ)), fun s j b hs => ?_,
    fun s j b hs => ?_⟩
  · exact (hXi s j b hs).add ((hΛ.int s j b hs).const_mul
      ((nfree (Function.update s.1 j (some (b, true))) : ℕ) : ℝ))
  · have h1 := nfree_upd s.1 j hs (b, true)
    have e := nfree_eq s j hs b
    have hm : Integrable (fun z => (nfree (accU Y s j b z).1 : ℝ) * Λ (accU Y s j b z)) (gaussian ι) :=
      (hΛ.int s j b hs).const_mul ((nfree (Function.update s.1 j (some (b, true))) : ℕ) : ℝ)
    rw [Estep_add A (hXi s j b hs) hm]
    have hE : Estep A (fun s => (nfree s.1 : ℝ) * Λ s) s j b =
        (nfree (Function.update s.1 j (some (b, true))) : ℝ) * Estep A Λ s j b := by
      unfold Estep
      simp only [accU_fst, rejU_fst, e, integral_const_mul]
      ring
    rw [hE, one_mul]
    have h2 := hinc s j b hs
    have h3 := hΛ.le s j b hs
    rw [one_mul] at h3
    have h4 : ((nfree s.1 : ℕ) : ℝ) = (nfree (Function.update s.1 j (some (b, true))) : ℝ) + 1 := by
      rw [← h1]; push_cast; ring
    rw [h4]
    have h5 : (0 : ℝ) ≤ (nfree (Function.update s.1 j (some (b, true))) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h3 h5]

lemma nfree_init : nfree (init ι J V).1 = Fintype.card J := by
  simp [nfree, init]

lemma nused_init : nused (init ι J V).1 = 0 := by
  simp [nused, init]

lemma nfree_add_nused (d : Dst J V) : nfree d + nused d = Fintype.card J := by
  unfold nfree nused
  rw [← Finset.card_univ, ← card_filter_add_card_filter_not (s := univ) (fun j => (d j).isNone = true)]
  congr 2
  ext j
  simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]

end PotP

open Mldsa.LawG.Ad.PotP in
theorem specPot : SpecPot ι J V := by
  intro Y A _ _
  refine ⟨fun c => Ad.PotP.sup_const A c, fun σ f f' hf hf' => supG_add A hf hf',
    fun σ f c hc hf => supG_const_mul A c hc hf, fun σ f hσ hf _ => sup_nfree A hσ hf,
    fun σ f hσ hf => supG_nused A hσ hf, fun c hc => pot_const A c hc,
    fun f f' c c' hf hf' => pot_add A hf hf', fun f c k hk hf => pot_const_mul A k hk hf,
    fun f f' c c' hff hc hf' => pot_mono A hff hc hf',
    fun T f c hf => pot_sum A T f c hf,
    fun X Λ hXm hXi hΛ _ hinc => sup_incr A X Λ hXm hXi hΛ hinc,
    nfree_init, nused_init, nfree_add_nused⟩

end Mldsa.LawG.Ad
