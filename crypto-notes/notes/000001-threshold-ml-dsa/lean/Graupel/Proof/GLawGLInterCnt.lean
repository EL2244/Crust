import Graupel.Proof.GLawGLInterBase
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.Inter

open Graupel.Rejection.Abstract (Layout Move)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep nI)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V] {Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

lemma used_succ (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (t : ℕ) (h : Past A₀ Λ ι t) (o : Shown Λ ι) :
    used ch t h ⊆ used ch (t + 1) ((h, o) : Past A₀ Λ ι t × Shown Λ ι) := by
  rcases hc : (ch t h : Option (β × J × V)) with _ | m
  · simp [used, hc]
  · simp [used, hc, subset_insert]

lemma used_le (ch : ∀ t, Past A₀ Λ ι t → Move β J V) {M : ℕ} :
    ∀ T, (∀ h : Past A₀ Λ ι T, (used ch T h).card ≤ M) →
      ∀ t ≤ T, ∀ h : Past A₀ Λ ι t, (used ch t h).card ≤ M
  | 0, hT, t, ht, h => by
    obtain rfl : t = 0 := by omega
    exact hT h
  | T + 1, hT, t, ht, h => by
    rcases Nat.lt_or_ge t (T + 1) with hlt | hge
    · exact used_le ch T (fun h' => (card_le_card (used_succ ch T h'
        (((none : Option Λ), (false, 0)) : Shown Λ ι))).trans (hT _)) t (by omega) h
    · obtain rfl : t = T + 1 := by omega
      exact hT h

lemma sum_nused_le (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (t : ℕ) (h : Past A₀ Λ ι t) :
    ∑ B, nused (stB Y ch B t h).1 ≤ (used ch t h).card := by
  have e : ∑ B, nused (stB Y ch B t h).1 =
      ((univ : Finset (β × J)).filter fun p => ((stB Y ch p.1 t h).1 p.2).isSome).card := by
    rw [card_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun B _ => ?_
    rw [nused, card_filter]
  rw [e]
  refine card_le_card fun p hp => ?_
  rw [mem_filter] at hp
  exact used_of_ne (Y := Y) ch p.1 t h p.2 (Option.isSome_iff_ne_none.1 hp.2)

def ntouch (Y : Layout ι J) (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (t : ℕ) (h : Past A₀ Λ ι t) : ℕ :=
  (univ.filter fun B => nused (stB Y ch B t h).1 ≠ 0).card

lemma ntouch_le_sum (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (t : ℕ) (h : Past A₀ Λ ι t) :
    ntouch Y ch t h ≤ ∑ B, nused (stB Y ch B t h).1 := by
  rw [ntouch, card_eq_sum_ones]
  calc ∑ B ∈ univ.filter (fun B => nused (stB Y ch B t h).1 ≠ 0), 1
      ≤ ∑ B ∈ univ.filter (fun B => nused (stB Y ch B t h).1 ≠ 0), nused (stB Y ch B t h).1 :=
        sum_le_sum fun B hB => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hB).2
    _ ≤ ∑ B, nused (stB Y ch B t h).1 := sum_le_sum_of_subset (filter_subset _ _)

lemma ntouch_le_card (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (t : ℕ) (h : Past A₀ Λ ι t) :
    ntouch Y ch t h ≤ Fintype.card β := by
  rw [ntouch]; exact (card_filter_le _ _).trans (by rw [card_univ])

def fresh (Y : Layout ι J) (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (t : ℕ) (a : Past A₀ Λ ι t) : ℕ :=
  match (ch t a : Option (β × J × V)) with
  | none => 0
  | some m => if nused (stB Y ch m.1 t a).1 = 0 then 1 else 0

lemma nused_upd_ne {s : St ι J (V × Λ)} {j : J} (B0 : β) (a : V) (l : Λ) (o : Response ι) :
    nused (upd Y B0 (some (B0, j, a) : Option (β × J × V))
      (((some l : Option Λ), o) : Shown Λ ι) s).1 ≠ 0 := by
  intro hz
  rw [Ad.Inter.nused_eq_zero] at hz
  have := hz j
  rcases o with ⟨_ | _, z⟩ <;> simp [upd_self_acc, upd_self_rej, accU, rejU] at this

lemma ntouch_succ (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (t : ℕ) (a : Past A₀ Λ ι t) (l : Λ)
    (o : Response ι) : ntouch Y ch (t + 1) ((a, ((some l : Option Λ), o)) : Past A₀ Λ ι t × Shown Λ ι) =
      ntouch Y ch t a + fresh Y ch t a := by
  unfold ntouch fresh
  rcases hc : (ch t a : Option (β × J × V)) with _ | ⟨B0, j, b⟩
  · simp only [add_zero]
    congr 1
    refine filter_congr fun B _ => ?_
    rw [stB_succ, hc, upd_none]
  · simp only
    have hs : ∀ B, stB Y ch B (t + 1) ((a, ((some l : Option Λ), o)) : Past A₀ Λ ι t × Shown Λ ι) =
        if B = B0 then upd Y B0 (some (B0, j, b) : Option (β × J × V))
          (((some l : Option Λ), o) : Shown Λ ι) (stB Y ch B0 t a)
        else stB Y ch B t a := fun B => by
      rw [stB_succ, hc]
      by_cases hB : B = B0
      · subst hB; simp
      · simp [hB, upd_other (Ne.symm hB)]
    have hn := nused_upd_ne (Y := Y) (s := stB Y ch B0 t a) (j := j) B0 b l o
    have e : (univ.filter fun B => nused (stB Y ch B (t + 1)
        ((a, ((some l : Option Λ), o)) : Past A₀ Λ ι t × Shown Λ ι)).1 ≠ 0) =
        insert B0 (univ.filter fun B => nused (stB Y ch B t a).1 ≠ 0) := by
      ext B
      simp only [mem_filter, mem_univ, true_and, mem_insert, hs]
      by_cases hB : B = B0
      · subst hB; simp [hn]
      · simp [hB]
    rw [e]
    by_cases h0 : nused (stB Y ch B0 t a).1 = 0
    · rw [card_insert_of_notMem (by simp [h0]), if_pos h0]
    · rw [insert_eq_of_mem (by simp [h0]), if_neg h0, add_zero]

lemma lint_baseR_congr {A : Tests Y V Λ Ξ} (B : β) (j : J) (a : V) {f g : Shown Λ ι → ℝ≥0∞}
    (hfg : ∀ (l : Λ) (o : Response ι), f (((some l : Option Λ), o) : Shown Λ ι) =
      g (((some l : Option Λ), o) : Shown Λ ι)) :
    ∫⁻ o, f o ∂(baseR A (some (B, j, a) : Option (β × J × V))) =
      ∫⁻ o, g o ∂(baseR A (some (B, j, a) : Option (β × J × V))) := by
  refine lintegral_congr_ae ?_
  have hN : MeasurableSet {o : Shown Λ ι | (o.1 : Option Λ) = none} :=
    measurable_fst (show MeasurableSet ({none} : Set (Label Λ)) from trivial)
  have h0 : baseR A (some (B, j, a) : Option (β × J × V)) {o : Shown Λ ι | (o.1 : Option Λ) = none} = 0 := by
    simp only [baseR, Measure.coe_finsetSum, Finset.sum_apply, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hG0 : Measurable fun z : ι → ℝ =>
        ((((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) z))) : Shown Λ ι) :=
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)).comp
        (Ad.Inter.measurable_mask' _)
    rw [Measure.map_apply hG0 hN, Measure.dirac_apply' _ hN]
    have e1 : (fun z : ι → ℝ => ((((some l : Option Λ), (true, Graupel.Rejection.Abstract.restrict (Y.I j) z))) : Shown Λ ι)) ⁻¹'
        {o : Shown Λ ι | (o.1 : Option Λ) = none} = ∅ := by
      ext z; simp
    rw [e1]
    simp
  refine measure_mono_null (fun o ho => ?_) h0
  simp only [Set.mem_setOf_eq]
  rcases o with ⟨_ | l, o⟩
  · rfl
  · exact absurd (hfg l o) ho

end Mldsa.LawG.Lb.Inter
