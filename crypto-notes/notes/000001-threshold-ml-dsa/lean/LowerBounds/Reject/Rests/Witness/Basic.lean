import LowerBounds.Reject.Rests.Statement
import LowerBounds.Reject.Masked.Counts.Witness.Favoured
/-! # The cut on whole rests lies in the class -/
noncomputable section
namespace LowerBounds.Reject.Rests.Witness
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Witness LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Gauss (Vec negacyclic width65 Hard)
open scoped NNReal ENNReal

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

theorem ratio_eq {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (h : Fin T) (C : Matrix (Fin n) (Fin n) ℝ) (u y : Vec R n) :
    (gauss S).ratio h C (u, y) = exp (-(T * pair S y (act C u)) - T * pair S (act C u) (act C u) / 2) := by
  have hT : (0:ℝ) < T := by exact_mod_cast h.pos
  unfold Gauss.Model.ratio Gauss.Model.pieceDensity
  rw [← prod_div_distrib]
  have : ∀ rk : Fin R × Fin n, gaussianPDFReal 0 ((gauss S).pieceVar h rk.1) ((y + (gauss S).mul C u) rk) /
      gaussianPDFReal 0 ((gauss S).pieceVar h rk.1) (y rk) =
      exp (-(T * (y rk * act C u rk / S.width rk.1 ^ 2)) - T * (act C u rk * act C u rk / S.width rk.1 ^ 2) / 2) := by
    intro rk
    have hw := hS.2.2.2.2.1 rk.1
    have hv : (((gauss S).pieceVar h rk.1 : ℝ≥0) : ℝ) = 1 / T * S.width rk.1 ^ 2 := Real.coe_toNNReal _ (show 0 ≤ 1 / (T : ℝ) * S.width rk.1 ^ 2 by positivity)
    simp only [gaussianPDFReal, hv]
    rw [mul_div_mul_left _ _ (by positivity), ← exp_sub]
    congr 1
    have : ((gauss S).mul C u) rk = act C u rk := rfl
    simp only [Pi.add_apply, this]; field_simp; ring
  simp only [this]
  rw [← exp_sum]; congr 1; simp [pair, sum_sub_distrib, mul_sum, sum_div]

/-- The cut on whole parts reads one score. -/
theorem reads_cut {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (v : Fin T → Fin M → ℝ) (g : ℝ≥0) :
    Reads (cutTest S v g) v .score := by
  intro d E y y' h
  have : tilt S v d E y = tilt S v d E y' := prod_congr rfl fun i _ => by
    have hi : pair S (y i) (act (S.chal d) (comb E (v i))) = pair S (y' i) (act (S.chal d) (comb E (v i))) := h i
    simp only [one, ratio_eq hS, hi]
  simp only [cutTest, this]

/-- One score is a latent, for a challenge in the ring. -/
theorem latent_of_score {S : Model T R n M D} {v : Fin T → Fin M → ℝ} (he : Even n)
    (hc : ∀ d, ∃ c : Fin n → ℝ, S.chal d = ∑ j, c j • rot j) (h : Reads S v .score) : Reads S v .latent := by
  refine ⟨he, hc, fun d E y y' hy => h d E y y' fun i => ?_⟩
  obtain ⟨c, hc⟩ := hc d
  have e : ∀ z x : Vec R n, pair S z (act (∑ j, c j • rot j) x) = ∑ j, c j * pair S z (act (rot j) x) := fun z x => by
    simp only [pair, act, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul, mul_sum, sum_div]
    rw [sum_congr rfl fun rk _ => sum_comm, sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun rk _ => sum_congr rfl fun k _ => by ring
  rw [hc, e, e]
  exact sum_congr rfl fun j _ => by rw [hy i j]

/-- ML-DSA's challenges lie in the ring. -/
theorem nega_rot (c : Fin 256 → ℤ) : negacyclic c = ∑ j, (c j : ℝ) • rot j := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_eq_single (a - b)]
  · have hv := Fin.val_sub a b
    simp only [negacyclic, rot]
    by_cases h : b ≤ a
    · have : a.val = b.val + (a - b).val := by have : b.val ≤ a.val := h; omega
      simp [h, ← this]
    · have h' : a.val < b.val := by simpa using h
      have h1 : ¬ a.val = b.val + (a - b).val := by omega
      have h2 : a.val + 256 = b.val + (a - b).val := by omega
      simp [h, h1, h2]
  · intro j _ hj
    have hv := Fin.val_sub a b
    have hj' : j.val ≠ (a - b).val := fun e => hj (Fin.ext e)
    have h1 : ¬ a.val = b.val + j.val := by omega
    have h2 : ¬ a.val + 256 = b.val + j.val := by omega
    simp [rot, h1, h2]
  · simp

/-- On parts of the key, some cut is key-free and passes with a positive chance. -/
theorem cut_exists (ι : Type) (S : Model T R n M D) (miss : ι → Finset (Fin T))
    (lack : ι → Fin M → ℝ) (v : Fin T → Fin M → ℝ) (τ ε : ℝ) (hS : S.Ok τ) (hm : ∀ J, (miss J).Nonempty)
    (hv : Parts S.key miss lack v) (hε : 0 < ε) :
    ∃ g, Masked.KeyFree (cutTest S v g) miss lack ε ∧ 0 < (cutTest S v g).pass := by
  have := hS.1
  have three : ∀ {F : D × (Fin M → Vec R n) × (Fin T → Vec R n) → ℝ≥0∞}, Measurable F →
      ∫⁻ p, F p ∂S.data.prod (S.hidden.prod S.pieces) = ∫⁻ d, ∫⁻ E, ∫⁻ y, F (d, E, y) ∂S.pieces ∂S.hidden ∂S.data :=
    fun hF => by
      rw [lintegral_prod _ hF.aemeasurable]
      exact lintegral_congr fun d => lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable
  have ht := measurable_tilt hS v
  obtain ⟨g, h1, h2⟩ := exists_level (S.data.prod (S.hidden.prod S.pieces)) ht
    (by rw [three ht.coe_nnreal_ennreal]; simp [tilt_mean hS]) hε
  have hc := (measurable_const (a := (1 : ℝ≥0))).min (ht.const_mul g)
  rw [three hc.coe_nnreal_ennreal] at h1 h2
  rw [three (Gauss.measurable_hell hc.coe_nnreal_real (ht.const_mul g).coe_nnreal_real)] at h2
  refine ⟨g, fun J => ?_, h1⟩
  obtain ⟨G, hG, h⟩ := near (cutTest_ok hS v g) (hm J) hv.1 (hv.2 J) g
  exact ⟨G, hG, h.trans h2⟩

/-- With ML-DSA's challenges the cut lies in both classes. -/
theorem reads_both {S : Model T 11 256 M D} {τ : ℝ} (hS : S.Ok τ) {c : D → Fin 256 → ℤ} (hc : ∀ d, S.chal d = negacyclic (c d))
    (v : Fin T → Fin M → ℝ) (g : ℝ≥0) : ∀ k, Reads (cutTest S v g) v k
  | .score => reads_cut hS v g
  | .latent => latent_of_score (by decide) (fun d => ⟨_, (hc d).trans (nega_rot (c d))⟩) (reads_cut hS v g)

/-- A test that reads no piece lies in both classes. -/
theorem reads_blind {S : Model T 11 256 M D} {c : D → Fin 256 → ℤ} (hc : ∀ d, S.chal d = negacyclic (c d))
    (h : ∀ d E y y', S.acc d E y = S.acc d E y') (v : Fin T → Fin M → ℝ) : ∀ k, Reads S v k
  | .score => fun d E y y' _ => h d E y y'
  | .latent => latent_of_score (by decide) (fun d => ⟨_, (hc d).trans (nega_rot (c d))⟩) fun d E y y' _ => h d E y y'

/-- The test that never passes is key-free at any error. -/
theorem idle_keyFree {ι : Type} {S : Model T R n M D} (h : S.acc = fun _ _ _ => 0) (miss : ι → Finset (Fin T))
    (lack : ι → Fin M → ℝ) (ε : ℝ) : Masked.KeyFree S miss lack ε := fun J => ⟨fun _ => 0, measurable_const, by
  have z : ∫⁻ z : Vec R n, ENNReal.ofReal (Measure.rnDeriv 0 volume z).toReal = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0) ((Measure.rnDeriv_zero volume).mono fun z hz => by simp [hz])]; simp
  simp [Model.simError, Model.passDist, h, Gauss.hell, z]⟩

variable {N : ℕ}

/-- The coalition of all signers of `S` but `h`. -/
def drop (S : Sets N T) (h : Fin T) : Sets N (T - 1) :=
  ⟨S.1.erase (S.1.orderEmbOfFin S.2 h), by rw [card_erase_of_mem (S.1.orderEmbOfFin_mem S.2 h), S.2]⟩

theorem miss_drop (S : Sets N T) (h : Fin T) : miss S (drop S h) = {h} := by
  ext i; simp [miss, drop]

theorem eq_drop {S : Sets N T} {J : Sets N (T - 1)} {h : Fin T} (hJ : miss S J = {h}) : J = drop S h := by
  refine Subtype.ext (eq_of_subset_of_card_le (fun x hx => ?_) (J.2.trans (drop S h).2.symm).le).symm
  obtain ⟨hne, hx⟩ := mem_erase.1 hx
  obtain ⟨i, rfl⟩ : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [range_orderEmbOfFin]; exact hx
  by_contra hi
  have : i ∈ miss S J := by simpa [miss] using hi
  rw [hJ, mem_singleton] at this
  exact hne (by rw [this])

/-- Vectors that are dual to the directions of the coalitions are held rests. -/
theorem held_of_dual {ψ : Sets N (T - 1) → Fin M → ℝ} (S : Sets N T) {v : Fin T → Fin M → ℝ}
    (hv : ∀ h J, v h ⬝ᵥ ψ J = if J = drop S h then 1 else 0) : Held ψ S v := fun J h =>
  ⟨fun hh => by rw [hv, if_neg fun e => hh (by rw [e, miss_drop]; exact mem_singleton_self h)],
    fun hh => by rw [hv, if_pos (eq_drop hh)]⟩

theorem card_sets : (Fintype.card (Sets 25 (17 - 1)) : ℝ) ≤ 2 ^ 25 := by
  have := Fintype.card_subtype_le (fun J : Finset (Fin 25) => #J = 17 - 1)
  rw [Fintype.card_finset, Fintype.card_fin] at this
  exact_mod_cast this

theorem factor_le (hT : 0 < T) {v : Fin T → Fin M → ℝ} {b : ℝ} (h : ∀ i, v i ⬝ᵥ v i ≤ b) : factor v ≤ b := by
  rw [factor, div_le_iff₀ (by exact_mod_cast hT)]
  simpa [mul_comm] using sum_le_card_nsmul univ _ _ fun i _ => h i

end LowerBounds.Reject.Rests.Witness
