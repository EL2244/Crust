import Common.Tools.Given
import Common.Tools.StatDistBind
import Common.Tools.OracleTable

/-! # Tables that are filled from a uniform function, values drawn before their streams, and keys that meet -/
noncomputable section
namespace MoulinTables.Opened.Near
open Common Finset Function Classical
open scoped ENNReal
variable {J ι V W : Type} {U : J → Type}

/-- The entries of the table, and those of the function elsewhere. -/
def fill (T : (j : J) → Option (U j)) (t : (j : J) → U j) : (j : J) → U j := fun j => (T j).getD (t j)
theorem fill_none (t : (j : J) → U j) : fill (fun _ => none) t = t := rfl
theorem fill_some {T : (j : J) → Option (U j)} {j v} (h : T j = some v) (t) : fill T t j = v := by simp only [fill, h, Option.getD_some]

theorem fill_one [DecidableEq J] [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] [Fintype ((j : J) → U j)] {T : (j : J) → Option (U j)} {c : J} (h : T c = none)
    (g : ((j : J) → U j) → ℝ≥0∞) : mean (unif ((j : J) → U j)) (fun t => g (fill T t)) =
      mean (unif (U c)) fun v => mean (unif ((j : J) → U j)) fun t => g (fill (update T c (some v)) t) := by
  let e : Equiv.Perm (U c × ((j : J) → U j)) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have k := mean_unif_equiv e fun z => g (fill T z.2)
  simp only [mean_unif_prod, mean_const] at k
  rw [← k]
  refine congrArg _ (funext fun v => congrArg _ (funext fun t => congrArg g (funext fun j => ?_)))
  by_cases d : j = c
  · subst d; simp [fill, h, e]
  · simp [fill, e, update_of_ne d]

/-- The table with new entries at the places `e i`. -/
def overlay (e : ι → J) (w : ι → V) (T : J → Option V) : J → Option V := fun y => if h : ∃ i, y = e i then some (w h.choose) else T y
theorem overlay_at {e : ι → J} (inj : Injective e) (w : ι → V) (T) (i : ι) : overlay e w T (e i) = some (w i) := by
  have h : ∃ i', e i = e i' := ⟨i, rfl⟩
  rw [overlay, dif_pos h, ← inj h.choose_spec]
theorem fill_many [Fintype V] [Nonempty V] [Fintype (J → V)] [Fintype (ι → V)] {e : ι → J} (inj : Injective e) {T : J → Option V}
    (h : ∀ i, T (e i) = none) (g : (J → V) → ℝ≥0∞) : mean (unif (J → V)) (fun t => g (fill T t)) =
      mean (unif (ι → V)) fun w => mean (unif (J → V)) fun t => g (fill (overlay e w T) t) := by
  let put (w : ι → V) (t : J → V) : J → V := fun y => if h : ∃ i, y = e i then w h.choose else t y
  have at' (w t i) : put w t (e i) = w i := by
    have h : ∃ i', e i = e i' := ⟨i, rfl⟩
    simp only [put, dif_pos h, ← inj h.choose_spec]
  have twice (z : (ι → V) × (J → V)) : ((put z.1 z.2 ∘ e, put (z.2 ∘ e) (put z.1 z.2)) : (ι → V) × (J → V)) = z := by
    refine Prod.ext (funext (at' _ _)) (funext fun y => ?_)
    show put (z.2 ∘ e) (put z.1 z.2) y = z.2 y
    by_cases d : ∃ i, y = e i
    · obtain ⟨i, h⟩ := d; rw [h]; exact at' (z.2 ∘ e) _ i
    · simp only [put, dif_neg d]
  let E : Equiv.Perm ((ι → V) × (J → V)) := ⟨fun z => (z.2 ∘ e, put z.1 z.2), fun z => (z.2 ∘ e, put z.1 z.2), twice, twice⟩
  have k := mean_unif_equiv E fun z => g (fill T z.2)
  simp only [mean_unif_prod, mean_const] at k
  rw [← k]
  refine congrArg _ (funext fun w => congrArg _ (funext fun t => congrArg g (funext fun y => ?_)))
  show fill T (put w t) y = _
  by_cases d : ∃ i, y = e i
  · obtain ⟨i, rfl⟩ := d
    rw [fill_some (overlay_at inj w T i), fill, h, Option.getD_none, at']
  · simp only [fill, overlay, put, dif_neg d]

/-- A value is drawn first, and then a stream that reads as this value. -/
theorem value_first [Fintype V] [Nonempty V] (p : PMF W) (r : W → V) {δ : ℝ≥0∞} (near : excess (p.map r) (unif V) ≤ δ) {G : W → ℝ≥0∞}
    {G' : V → W → ℝ≥0∞} (one : ∀ w, G w ≤ 1) (le : ∀ w, G w ≤ G' (r w) w) :
    mean p G ≤ mean (unif V) (fun v => mean (given p fun w => r w = v) (G' v)) + δ := by
  let h (v : V) : ℝ≥0∞ := if p.toOuterMeasure {w | r w = v} = 0 then 0 else mean (given p fun w => r w = v) G
  have a : mean p G = mean (p.map r) h := by
    have e (v : V) : p.map r v * h v = mean p fun w => if r w = v then G w else 0 := by
      have : p.map r v = p.toOuterMeasure {w | r w = v} := by
        rw [← mean_ind_eq, mean_map, mean_ind]
      rw [this, ← mul_mean_given]
      simp only [h]
      split
      · simp [*]
      · rfl
    conv_rhs => rw [mean, tsum_fintype]
    simp only [e]
    rw [← mean_sum]
    simp
  have b (v : V) : h v ≤ mean (given p fun w => r w = v) (G' v) := by
    simp only [h]
    split
    · exact zero_le
    · exact mean_mono _ fun w hw => (le w).trans_eq (by rw [given_passes ‹_› hw])
  have c (v : V) : h v ≤ 1 := by
    simp only [h]
    split
    exacts [zero_le, mean_le_one _ one]
  exact a.trans_le ((mean_le_add_excess _ _ c).trans (add_le_add (mean_mono _ fun v _ => b v) near))

/-- New keys meet a key in use or each other. -/
def Meet {n : ℕ} (K : Finset V) (κ : Fin n → V) : Prop := ∃ k ∈ (univ : Finset (Fin n)), κ k ∈ K ∪ (univ.erase k).image κ
theorem meet_le [Fintype V] [Nonempty V] {n : ℕ} (K : Finset V) :
    mean (unif (Fin n → V)) (fun κ => ind (Meet K κ)) ≤ n * ((#K + n : ℕ) / Fintype.card V) := by
  refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul]))
  have := fill_one (T := fun _ : Fin n => (none : Option V)) (c := k) rfl fun κ => ind (κ k ∈ K ∪ (univ.erase k).image κ)
  refine this.trans_le ?_
  rw [mean_comm]
  refine mean_le _ fun κ _ => ?_
  refine le_trans (le_of_eq (congrArg _ (funext fun v => ?_))) (mean_unif_set ((K ∪ (univ.erase k).image κ : Finset V) : Set V) (#K + n) ?_)
  · have e : (univ.erase k).image (fill (update (fun _ => none) k (some v)) κ) = (univ.erase k).image κ :=
      image_congr fun j hj => by simp [fill, update_of_ne (ne_of_mem_erase hj)]
    rw [e, fill_some (update_self ..)]
    exact ind_congr mem_coe.symm
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans ((card_erase_le).trans (card_fin n).le)) _)
theorem not_meet {n : ℕ} {K : Finset V} {κ : Fin n → V} (h : ¬ Meet K κ) : (∀ k, κ k ∉ K) ∧ Injective κ :=
  ⟨fun k a => h ⟨k, mem_univ _, mem_union_left _ a⟩, fun k k' e => by_contra fun d =>
    h ⟨k, mem_univ _, mem_union_right _ (mem_image.2 ⟨k', mem_erase.2 ⟨Ne.symm d, mem_univ _⟩, e.symm⟩)⟩⟩

end MoulinTables.Opened.Near
