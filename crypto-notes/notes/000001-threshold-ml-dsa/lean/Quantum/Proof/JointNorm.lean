import Quantum.Proof.JointNormBase
/-! # Means over cells are commuting orthogonal projections, and degree bounds influence -/
noncomputable section
namespace Quantum.Joint
open Classical Common Finset Matrix
variable {C Y M : Type} {S : Regs}

/-- Two tables trade their values on L. -/
def swap (L : Finset C) : Equiv.Perm ((C → Y) × (C → Y)) :=
  Function.Involutive.toPerm (fun p => (reset L p.1 p.2, reset L p.2 p.1)) fun p => by
    refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;> by_cases h : c ∈ L <;> simp [reset, h]
variable [Fintype C] [Fintype Y]
theorem sum_reset [AddCommMonoid M] (L : Finset C) (F : (C → Y) → M) :
    ∑ u, ∑ h, F (reset L u h) = Fintype.card (C → Y) • ∑ g, F g := by
  rw [← Fintype.sum_prod_type']
  refine (Equiv.sum_comp (swap L) fun p => F p.1).trans ?_
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  simp
theorem avg_avg (A B : Finset C) [Nonempty Y] (Ψ : State C Y S) : avg A (avg B Ψ) = avg (A ∪ B) Ψ := by
  funext h z
  simp only [avg, reset_union, ← Finset.sum_div]
  rw [Finset.sum_comm, sum_reset B fun w => Ψ (reset (A ∪ B) w h) z, nsmul_eq_mul, mul_div_cancel_left₀ _ card_ne]
variable [Nonempty Y]
theorem avg_idem (L : Finset C) (Ψ : State C Y S) : avg L (avg L Ψ) = avg L Ψ := by rw [avg_avg, Finset.union_self]
theorem avg_comm (A B : Finset C) (Ψ : State C Y S) : avg A (avg B Ψ) = avg B (avg A Ψ) := by
  rw [avg_avg, avg_avg, Finset.union_comm]
/-- A state that does not read L is its own mean. -/
theorem avg_of_still {L : Finset C} {Ψ : State C Y S} (H : ∀ u h, Ψ (reset L u h) = Ψ h) : avg L Ψ = Ψ := by
  funext h z
  simp only [avg, H, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ card_ne
theorem avg_pull (L : Finset C) (u : C → Y) (Ψ : State C Y S) : avg L (pull L u Ψ) = pull L u Ψ :=
  avg_of_still fun _ _ => by simp only [pull, reset_reset]
theorem avg_empty (Ψ : State C Y S) : avg ∅ Ψ = Ψ := avg_of_still fun _ _ => congrArg Ψ (funext fun c => by simp [reset])
theorem sum_nrm_pull (L : Finset C) (Ψ : State C Y S) : (∑ u, nrm (pull L u Ψ)) / Fintype.card (C → Y) = nrm Ψ := by
  simp only [nrm, pull, ← Finset.sum_div]
  rw [sum_reset L fun g => mass (Ψ g), nsmul_eq_mul, mul_div_assoc, mul_div_cancel_left₀ _ card_pos.ne']
theorem sum_nrm_pull_sub (L : Finset C) (Ψ : State C Y S) :
    (∑ u, nrm (pull L u Ψ - avg L Ψ)) / Fintype.card (C → Y) = rough L Ψ := by
  have e (u : C → Y) : pull L u Ψ - avg L Ψ = pull L u (Ψ - avg L Ψ) := funext fun h => by
    simp only [pull, Pi.sub_apply, avg_reset]
  simp only [e]
  exact sum_nrm_pull L _
/-- A mean over L is orthogonal to each state whose mean over L is 0. -/
theorem nrm_avg_add (L : Finset C) (Φ Χ : State C Y S) (H : avg L Χ = 0) : nrm (avg L Φ + Χ) = nrm (avg L Φ) + nrm Χ := by
  have key : ∑ h, star (avg L Φ h) ⬝ᵥ Χ h = 0 := by
    have e := sum_reset L fun h => star (avg L Φ h) ⬝ᵥ Χ h
    rw [Finset.sum_comm] at e
    simp only [avg_reset] at e
    have z : ∀ h, ∑ u, star (avg L Φ h) ⬝ᵥ Χ (reset L u h) = 0 := fun h => by
      rw [← dotProduct_sum]
      have : ∑ u, Χ (reset L u h) = 0 := funext fun z => by
        have := congrFun (congrFun H h) z
        simp only [avg, Pi.zero_apply, div_eq_zero_iff, card_ne, or_false] at this
        simpa only [Finset.sum_apply, Pi.zero_apply] using this
      rw [this, dotProduct_zero]
    simp only [z, Finset.sum_const_zero, nsmul_eq_mul] at e
    exact (mul_eq_zero.1 e.symm).resolve_left card_ne
  simp only [nrm, Pi.add_apply, mass_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, key, Complex.zero_re,
    mul_zero, add_zero, add_div]
theorem avg_sub_avg (L : Finset C) (Ψ : State C Y S) : avg L (Ψ - avg L Ψ) = 0 := by rw [avg_sub, avg_idem, sub_self]
theorem nrm_avg_add_rough (L : Finset C) (Φ Ψ : State C Y S) :
    nrm (avg L Φ + (Ψ - avg L Ψ)) = nrm (avg L Φ) + rough L Ψ := nrm_avg_add L Φ _ (avg_sub_avg L Ψ)
theorem nrm_split (L : Finset C) (Ψ : State C Y S) : nrm Ψ = nrm (avg L Ψ) + rough L Ψ := by
  rw [← nrm_avg_add_rough, add_sub_cancel]
theorem nrm_avg_le (L : Finset C) (Ψ : State C Y S) : nrm (avg L Ψ) ≤ nrm Ψ := by
  linarith [nrm_split L Ψ, rough_nonneg L Ψ]
theorem rough_le (L : Finset C) (Ψ : State C Y S) : rough L Ψ ≤ nrm Ψ := by
  linarith [nrm_split L Ψ, nrm_nonneg (avg L Ψ)]
/-- The squared distance from Ψ to the mean of Φ over L is that of the two means plus the part of Ψ that reads L. -/
theorem nrm_sub_avg (L : Finset C) (Ψ Φ : State C Y S) : nrm (Ψ - avg L Φ) = nrm (avg L (Ψ - Φ)) + rough L Ψ := by
  rw [← nrm_avg_add_rough, avg_sub]; congr 1; abel
theorem rough_union_le (A B : Finset C) (Ψ : State C Y S) : rough (A ∪ B) Ψ ≤ rough A Ψ + rough B Ψ := by
  rw [rough, ← avg_avg, nrm_sub_avg]
  linarith [nrm_avg_le A (Ψ - avg B Ψ), show rough B Ψ = nrm (Ψ - avg B Ψ) from rfl]
theorem rough_le_sum (L : Finset C) (Ψ : State C Y S) : rough L Ψ ≤ ∑ c ∈ L, rough {c} Ψ := by
  induction L using Finset.induction_on with
  | empty => simp [rough, avg_empty, nrm_zero]
  | insert c L hc ih =>
    rw [Finset.sum_insert hc, Finset.insert_eq]
    linarith [rough_union_le {c} L Ψ]
/-- The part that reads A splits at the mean over B. -/
theorem rough_split (A B : Finset C) (Ψ : State C Y S) : rough A Ψ = rough A (avg B Ψ) + rough A (Ψ - avg B Ψ) := by
  have e : Ψ - avg A Ψ = avg B (Ψ - avg A Ψ) + ((Ψ - avg B Ψ) - avg A (Ψ - avg B Ψ)) := by
    rw [avg_sub, avg_sub, avg_comm A B]; abel
  have z : avg B ((Ψ - avg B Ψ) - avg A (Ψ - avg B Ψ)) = 0 := by
    rw [avg_sub, avg_comm B A, avg_sub_avg, avg_zero, sub_self]
  rw [rough, e, nrm_avg_add B _ _ z, avg_sub, avg_comm B A]; rfl

/-- A sum of terms, each of which reads at most s cells of T. -/
inductive DegOn (T : Finset C) (s : ℕ) : State C Y S → Prop
  | junta (A : Finset C) (f : State C Y S) : (A ∩ T).card ≤ s → Junta A f → DegOn T s f
  | add {f g : State C Y S} : DegOn T s f → DegOn T s g → DegOn T s (f + g)
omit [Nonempty Y] in
theorem Junta.avg {A : Finset C} {f : State C Y S} (H : Junta A f) (L : Finset C) : Junta A (avg L f) := fun h h' e => by
  funext z
  simp only [Joint.avg]
  congr 1
  refine Finset.sum_congr rfl fun u _ => congrFun (H _ _ fun c hc => ?_) z
  simp only [reset]; split
  · rfl
  · exact e c hc
theorem DegOn.split {T : Finset C} {c : C} (hc : c ∉ T) {s : ℕ} {Ψ : State C Y S} (H : DegOn (insert c T) s Ψ) :
    DegOn T s (avg {c} Ψ) ∧ DegOn T (s - 1) (Ψ - avg {c} Ψ) ∧ (s = 0 → Ψ - avg {c} Ψ = 0) := by
  induction H with
  | junta A f hA hf =>
    refine ⟨.junta A _ ((Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert _ _))).trans hA)
      (hf.avg _), ?_⟩
    by_cases a : c ∈ A
    · have e : (A ∩ insert c T).card = (A ∩ T).card + 1 := by
        rw [Finset.inter_insert_of_mem a, Finset.card_insert_of_notMem (by simp [hc])]
      exact ⟨.junta A _ (by omega) fun h h' e => by
        simp only [Pi.sub_apply, hf h h' e, hf.avg {c} h h' e], fun s0 => by omega⟩
    · have z : f - avg {c} f = 0 := by
        rw [avg_of_still fun u h => hf _ _ fun x hx => ?_, sub_self]
        have : x ≠ c := fun e => a (e ▸ hx)
        simp [reset, this]
      exact ⟨z ▸ .junta ∅ _ (by simp) fun _ _ _ => rfl, fun _ => z⟩
  | @add f g _ _ ih ih' =>
    have e : f + g - avg {c} (f + g) = (f - avg {c} f) + (g - avg {c} g) := by rw [avg_add]; abel
    rw [e, avg_add]
    exact ⟨.add ih.1 ih'.1, .add ih.2.1 ih'.2.1, fun s0 => by rw [ih.2.2 s0, ih'.2.2 s0, add_zero]⟩
theorem DegOn.influence (T : Finset C) : ∀ (s : ℕ) (Ψ : State C Y S), DegOn T s Ψ → ∑ c ∈ T, rough {c} Ψ ≤ s * nrm Ψ := by
  induction T using Finset.induction_on with
  | empty => exact fun s Ψ _ => by simpa using mul_nonneg (Nat.cast_nonneg s) (nrm_nonneg Ψ)
  | insert c T hc ih =>
    intro s Ψ H
    obtain ⟨h0, h1, hz⟩ := H.split hc
    have a := ih _ _ h0
    have b := ih _ _ h1
    have e : ∑ x ∈ T, rough {x} Ψ = ∑ x ∈ T, rough {x} (avg {c} Ψ) + ∑ x ∈ T, rough {x} (Ψ - avg {c} Ψ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => rough_split _ _ _
    have r : rough {c} Ψ = nrm (Ψ - avg {c} Ψ) := rfl
    rw [Finset.sum_insert hc, e, nrm_split {c} Ψ, r]
    rcases s with _ | s
    · rw [hz rfl, nrm_zero] at *; simp only [Nat.cast_zero, zero_mul, mul_zero] at *; linarith
    · simp only [Nat.add_sub_cancel] at b; push_cast at *; linarith
/-- The total influence is at most the degree times the squared norm. -/
theorem Deg.influence {s : ℕ} {Ψ : State C Y S} (H : Deg s Ψ) : ∑ c, rough {c} Ψ ≤ s * nrm Ψ := by
  refine DegOn.influence _ s Ψ ?_
  induction H with
  | junta A f hA hf => exact .junta A f (by simpa using hA) hf
  | add _ _ ih ih' => exact .add ih ih'
end Quantum.Joint
/-- All facts of Norms. -/
theorem Quantum.Joint.norms : Quantum.Joint.Norms := fun _ _ _ _ _ _ Ψ Φ L =>
  ⟨nrm_const, fun c => sum_nrm_cut c Ψ, fun u => avg_pull L u Ψ, sum_nrm_pull L Ψ, sum_nrm_pull_sub L Ψ,
    nrm_avg_add_rough L Φ Ψ, rough_le_sum L Ψ, fun _ H => H.influence⟩
