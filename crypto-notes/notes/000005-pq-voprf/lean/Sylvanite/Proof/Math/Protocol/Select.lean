import Sylvanite.Spec.Select
import Sylvanite.Proof.Math.Privacy.Close
import Sylvanite.Proof.Math.Ring.Params
/-! Soundness of the selector laws: single (folded or not) and batch. -/
open scoped ENNReal
namespace Sylvanite
open Privacy

theorem Pr_uniform {α} [Fintype α] [Nonempty α] (E : α → Prop) [DecidablePred E] :
    Pr (PMF.uniformOfFintype α) E = (Finset.univ.filter E).card / (Fintype.card α : ℝ≥0∞) := by
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply, ← Fintype.card_subtype]
  congr!

/-- An event with at most one outcome has at most the probability of one outcome. -/
theorem Pr_uniform_le_inv {α} [Fintype α] [Nonempty α] (E : α → Prop)
    (h : ∀ a b, E a → E b → a = b) : Pr (PMF.uniformOfFintype α) E ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [Pr_uniform, ← one_div]
  gcongr
  exact_mod_cast Finset.card_le_one.2 fun a ha b hb =>
    h a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2

namespace Params
variable (P : Params)

/-- The chunk that holds check slot `j`. -/
def grpOf (j : Fin P.nChk) : Fin P.nGrp :=
  ⟨j.val / P.f, Nat.div_lt_of_lt_mul (mul_comm P.nGrp P.f ▸ j.2.trans_le P.hgrp)⟩

theorem fold_one (hf : P.f = 1) (z : Fin P.nChk → P.F) (j : Fin P.nChk) :
    P.fold z (P.grpOf j) = z j := by
  unfold fold
  rw [Finset.prod_eq_single j]
  · simp [hf, Nat.mod_one]
  · intro k hk hne
    simp [grpOf, hf, Fin.val_inj] at hk
    exact absurd hk hne
  · exact fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)).elim

/-- The bit positions set by `b` in chunk `γ`. -/
def bitSet (b : Fin P.nChk → Bool) (γ : Fin P.nGrp) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin P.nChk => j.val / P.f = γ.val ∧ b j).image fun j => j.val % P.f

theorem fold_bits (δ : P.F) (b : Fin P.nChk → Bool) (γ : Fin P.nGrp) :
    P.fold (fun j => if b j then δ else 1) γ = δ ^ ∑ i ∈ P.bitSet b γ, 2 ^ i := by
  rw [bitSet, Finset.sum_image, ← Finset.prod_pow_eq_pow_sum, fold, ← Finset.filter_filter,
    Finset.prod_filter (fun j => b j = true)]
  · refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · intro j hj k hk h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hk h
    ext
    rw [← Nat.div_add_mod j.val P.f, ← Nat.div_add_mod k.val P.f, hj.1, hk.1, h]

theorem mem_bitSet (b : Fin P.nChk → Bool) (j : Fin P.nChk) :
    j.val % P.f ∈ P.bitSet b (P.grpOf j) ↔ b j := by
  rw [bitSet, Finset.mem_image]
  refine ⟨?_, fun h => ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, h⟩, rfl⟩⟩
  rintro ⟨k, hk, h2⟩
  obtain ⟨h1, hb⟩ : k.val / P.f = j.val / P.f ∧ b k := (Finset.mem_filter.1 hk).2
  have : k = j := by
    ext; rw [← Nat.div_add_mod j.val P.f, ← Nat.div_add_mod k.val P.f, h1, h2]
  exact this ▸ hb

/-- A wrong factor makes the folded values determine the bits. -/
theorem fold_bits_injective (hl : ∀ r, r.Prime → r ∣ P.l → 2 ^ P.f ≤ r) {δ : P.F}
    (hδ : δ ^ P.l = 1) (h1 : δ ≠ 1) :
    Function.Injective fun b : Fin P.nChk → Bool => P.fold fun j => if b j then δ else 1 := by
  have hd : orderOf δ ∣ P.l := orderOf_dvd_of_pow_eq_one hδ
  have hpos : 0 < orderOf δ := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero P.l_ne_zero)
  have ho : 2 ^ P.f ≤ orderOf δ :=
    (hl _ (Nat.minFac_prime (mt orderOf_eq_one_iff.1 h1)) ((Nat.minFac_dvd _).trans hd)).trans
      (Nat.minFac_le hpos)
  have hlt : ∀ b γ, ∑ i ∈ P.bitSet b γ, 2 ^ i < orderOf δ := fun b γ => by
    refine (Nat.geomSum_lt le_rfl fun k hk => ?_).trans_le ho
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
    exact Nat.mod_lt _ P.hf
  intro b b' h
  funext j
  have := congrFun h (P.grpOf j)
  simp only [fold_bits] at this
  have := Finset.geomSum_injective le_rfl (pow_injOn_Iio_orderOf (hlt b _) (hlt b' _) this)
  rw [Bool.eq_iff_iff, ← mem_bitSet, ← mem_bitSet, this]

end Params

/-- **Single mode.** One main slot, and no prime factor of `l` below `2^f`. -/
theorem selSound_bits (P : Params) (h1 : P.nMain = 1) (i : Fin P.nMain)
    (hl : ∀ r, r.Prime → r ∣ P.l → 2 ^ P.f ≤ r) :
    SelSound P (selBits P.nChk i) (2 ^ P.nChk)⁻¹ := by
  intro δ hδ hne v
  have hi : δ i ≠ 1 := fun h => hne (funext fun k => by
    have : k = i := by ext; have := k.2; have := i.2; omega
    simpa [this] using h)
  rw [selBits, Pr_map]
  refine (Pr_uniform_le_inv _ fun b b' hb hb' => ?_).trans (by simp)
  refine P.fold_bits_injective hl (hδ i) hi ?_
  have e : ∀ b : Fin P.nChk → Bool, (fun j => ((if b j then some i else none).map δ).getD 1)
      = fun j => if b j then δ i else 1 := fun b => by funext j; split_ifs <;> rfl
  simpa only [e] using hb.trans hb'.symm

/-- A uniform permutation pulls `A` back to a given set with probability at most one over `n` choose `|A|`. -/
theorem Pr_perm_preimage {n : ℕ} (A T : Finset (Fin n)) :
    Pr (PMF.uniformOfFintype (Equiv.Perm (Fin n))) (fun σ => Finset.univ.filter (σ · ∈ A) = T)
      ≤ (n.choose A.card : ℝ≥0∞)⁻¹ := by
  classical
  let g : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ => Finset.univ.filter (σ · ∈ A)
  have hg : ∀ σ, (g σ).card = A.card := fun σ =>
    Finset.card_equiv σ (by simp [g])
  by_cases hT : T.card = A.card
  swap
  · rw [Pr_uniform, Finset.filter_false_of_mem]
    · simp
    · exact fun σ _ h => hT (h ▸ hg σ)
  have hfib : ∀ T' ∈ Finset.univ.powersetCard A.card,
      (Finset.univ.filter (g · = T')).card = (Finset.univ.filter (g · = T)).card := by
    intro T' hT'
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq T T'
      (hT.trans (Finset.mem_powersetCard.1 hT').2.symm)
    refine Finset.card_equiv (Equiv.mulRight τ) fun σ => ?_
    simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff, ← hτ,
      Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp, Finset.mem_map_equiv]
    exact ⟨fun h a => by simpa using h (τ a), fun h a => by simpa using h (τ.symm a)⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
    (t := Finset.univ.powersetCard A.card) fun σ _ => by simp [Finset.mem_powersetCard, hg]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hc : n.choose A.card ≠ 0 := fun h => by simp [h] at hsum
  rw [Pr_uniform, hsum, Nat.cast_mul, ENNReal.div_le_iff_le_mul (.inr (by simpa using hc)) (.inr (by simp)),
    ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hc) (by simp), one_mul]

theorem choose_le_choose_of_mem {n m a : ℕ} (h1 : m ≤ a) (h2 : a + m ≤ n) :
    n.choose m ≤ n.choose a := by
  have key : ∀ a, m ≤ a → a ≤ n / 2 → n.choose m ≤ n.choose a := fun a h => by
    induction a, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ a _ ih => exact fun h => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left h)
  by_cases h : a ≤ n / 2
  · exact key a h1 h
  · rw [← Nat.choose_symm (by omega : a ≤ n)]; exact key _ (by omega) (by omega)

/-- **Batch mode.** `reps` copies of each main slot and `nChk - nMain * reps` dummies, unfolded. -/
theorem selSound_batch (P : Params) (reps : ℕ) (hf : P.f = 1) (hn : P.nMain * reps ≤ P.nChk) :
    SelSound P (selBatch P.nMain reps P.nChk)
      (P.nChk.choose (min reps (P.nChk - P.nMain * reps)) : ℝ≥0∞)⁻¹ := by
  classical
  intro δ _ hne v
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  let A := Finset.univ.filter fun j => ((batchList P.nMain reps P.nChk j).map δ).getD 1 = 1
  rw [selBatch, Pr_map]
  refine le_trans (Pr_mono _ fun σ _ h => ?_)
    ((Pr_perm_preimage A (Finset.univ.filter fun j => v (P.grpOf j) = 1)).trans ?_)
  · ext j; simp [A, ← h, P.fold_one hf]
  · have hi2 : (i + 1) * reps ≤ P.nMain * reps := Nat.mul_le_mul_right _ i.2
    rw [add_one_mul] at hi2
    have h1 : P.nChk - P.nMain * reps ≤ A.card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := A)
        (fun j : Fin (P.nChk - P.nMain * reps) => ⟨P.nMain * reps + j, by omega⟩)
        (fun j _ => by simp [A, batchList]) fun j _ k _ h => by ext; simpa using h
      simpa using this
    have h2 : reps ≤ Aᶜ.card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Aᶜ)
        (fun j : Fin reps => ⟨i * reps + j, by omega⟩)
        (fun j _ => by
          have hj := j.2
          have e : (i * reps + j) / reps = i := by
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
          have : i * reps + j < P.nMain * reps := by omega
          simpa [A, batchList, this, e] using hi) fun j _ k _ h => by ext; simpa using h
      simpa using this
    rw [Finset.card_compl, Fintype.card_fin] at h2
    have h3 : A.card ≤ P.nChk := by simpa using A.card_le_univ
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast choose_le_choose_of_mem (by omega) (by omega))

/-- A sampler whose point probabilities exceed those of `D` by at most a factor `C` loses at most that factor. -/
theorem SelSound.of_dominated {P : Params} {D D' : PMF (Fin P.nChk → Option (Fin P.nMain))}
    {ε C : ℝ≥0∞} (h : SelSound P D ε) (hC : ∀ s, D' s ≤ C * D s) : SelSound P D' (C * ε) := by
  classical
  intro δ h1 h2 v
  refine le_trans ?_ (mul_le_mul_right (h δ h1 h2 v) C)
  rw [Pr_eq_tsum, Pr_eq_tsum, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun s => by split_ifs <;> simp [hC]

end Sylvanite
