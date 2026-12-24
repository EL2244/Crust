import Rime.Mldsa87.Proof.Lemmas.Spec
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical Function Filter
open scoped ENNReal
open Rime.Lemmas.OneRound.Tok (unif)
variable {β : Type}

theorem coins_on (p : PMF β) (S : Finset β) (n : ℕ) : ∃ f : Fin (n + 1) → β,
    ∀ b ∈ S, p b ≤ (unif (Fin (n + 1))).map f b + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let c : β → ℕ := fun b => ⌊((n + 1 : ℕ) : ℝ) * (p b).toReal⌋₊
  have hs : ∑ b ∈ S, (p b).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum fun b _ => p.apply_ne_top b]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (ENNReal.sum_le_tsum S).trans_eq p.tsum_coe)
  have hc : Fintype.card ((b : S) × Fin (c b)) ≤ Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [Finset.sum_coe_sort S c]
    have : ((∑ b ∈ S, c b : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      push_cast
      calc ∑ b ∈ S, (c b : ℝ) ≤ ∑ b ∈ S, ((n + 1 : ℕ) : ℝ) * (p b).toReal :=
            Finset.sum_le_sum fun b _ => Nat.floor_le (by positivity)
        _ ≤ _ := by rw [← Finset.mul_sum]; push_cast; exact mul_le_of_le_one_right (by positivity) hs
    exact_mod_cast this
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨b₀, -⟩ := p.support_nonempty
  refine ⟨extend e (fun x => x.1.1) fun _ => b₀, fun b hb => ?_⟩
  have h1 : (c b : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (unif (Fin (n + 1))).map (extend e (fun x => x.1.1) fun _ => b₀) b := by
    rw [PMF.map_apply]
    refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : Fin (c b) => e ⟨⟨b, hb⟩, i⟩)
      (fun i j h => by simpa using e.injective h) _)
    simp [e.injective.extend_apply, PMF.uniformOfFintype_apply]
  have h2 : p b * ((n + 1 : ℕ) : ℝ≥0∞) ≤ (c b : ℝ≥0∞) + 1 := by
    have := (Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * (p b).toReal)).le
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top b), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (c b),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact this)
  calc p b = p b * ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
    _ ≤ ((c b : ℝ≥0∞) + 1) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
    _ ≤ _ := by rw [add_mul, one_mul]; gcongr

theorem coins : Coins := by
  intro ι β _ p δ hδ
  have := Fintype.ofFinite ι
  have hh : δ / 2 ≠ 0 := (ENNReal.half_pos hδ.ne').ne'
  have tail (i : ι) : ∃ S : Finset β, ∑' b : {x // x ∉ S}, p i b ≤ δ / 2 :=
    ((ENNReal.tendsto_tsum_compl_atTop_zero (f := p i) (by simp)).eventually_le_const (pos_iff_ne_zero.2 hh)).exists
  choose S hS using tail
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (b := (∑ i, (S i).card : ℕ)) hh (by simp)
  choose f hf using fun i => coins_on (p i) (S i) n
  refine ⟨n, f, fun i => ?_⟩
  have h1 : ((S i).card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ δ / 2 := by
    refine ENNReal.div_le_of_le_mul' (le_trans ?_ (hn.le.trans ?_))
    · exact_mod_cast Finset.single_le_sum (f := fun i => (S i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    · gcongr; exact Nat.le_succ n
  calc Rime.tv (p i) ((unif (Fin (n + 1))).map (f i))
      ≤ ∑' b, ((if b ∈ S i then ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) + {x | x ∉ S i}.indicator (p i) b) :=
        ENNReal.tsum_le_tsum fun b => by
          by_cases hb : b ∈ S i
          · rw [if_pos hb]; exact le_add_right (tsub_le_iff_left.2 (hf i b hb))
          · rw [Set.indicator_of_mem (by exact hb)]; exact le_add_left tsub_le_self
    _ ≤ δ / 2 + δ / 2 := by
        rw [ENNReal.tsum_add, ← tsum_subtype, tsum_eq_sum (s := S i) fun b hb => if_neg hb,
          Finset.sum_congr rfl fun b hb => if_pos hb, Finset.sum_const, nsmul_eq_mul]
        exact add_le_add h1 (hS i)
    _ = δ := ENNReal.add_halves δ
end Rime.Lemmas.OneRound.Lat
