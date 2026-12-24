import MoulinMajority.Proof.ByteWords
open Common Moulin
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
open scoped ENNReal

theorem count_mod (K b m : ℕ) : #{x : Fin (K * 2 ^ b) | m ≤ x.val % 2 ^ b} = K * (2 ^ b - m) := by
  have e : #{x : Fin (K * 2 ^ b) | m ≤ x.val % 2 ^ b} = #{y : Fin K × Fin (2 ^ b) | m ≤ y.2.val} := by
    refine (Finset.card_bij (fun y _ => finProdFinEquiv.symm y) (fun y hy => ?_) (fun _ _ _ _ h => finProdFinEquiv.symm.injective h)
      (fun y hy => ⟨finProdFinEquiv y, ?_, by simp⟩))
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have : (finProdFinEquiv.symm y).2.val = y.val % 2 ^ b := by
        simp [finProdFinEquiv]
      rw [this]; exact hy
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have : (finProdFinEquiv y).val % 2 ^ b = y.2.val := by
        simp [finProdFinEquiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2.2]
      rw [this]; exact hy
  rw [e, show (univ.filter fun y : Fin K × Fin (2 ^ b) => m ≤ y.2.val) = univ ×ˢ univ.filter (fun c : Fin (2 ^ b) => m ≤ c.val) by
    ext y; simp, card_product, card_univ, Fintype.card_fin]
  congr 1
  have h : (univ.filter fun c : Fin (2 ^ b) => m ≤ c.val).map Fin.valEmbedding = Finset.Ico m (2 ^ b) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨hc, c.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_map Fin.valEmbedding, h, Nat.card_Ico]
theorem card_bad (w bits m K : ℕ) (h : 256 ^ w = K * 2 ^ bits) :
    #{B : Fin w → Fin 256 | m ≤ wordOf bits w B} = K * (2 ^ bits - m) := by
  rw [← count_mod K bits m]
  refine Finset.card_bij (fun B _ => finCongr h (finFunctionFinEquiv B)) (fun B hB => ?_)
    (fun a _ b _ e => finFunctionFinEquiv.injective ((finCongr h).injective e)) (fun y hy => ?_)
  · have hB' := (Finset.mem_filter.1 hB).2
    refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
    show m ≤ (finFunctionFinEquiv B).val % 2 ^ bits
    rw [finFunctionFinEquiv_apply]
    exact hB'
  · have hy' := (Finset.mem_filter.1 hy).2
    refine ⟨finFunctionFinEquiv.symm ((finCongr h).symm y), Finset.mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
    have e := congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply ((finCongr h).symm y))
    rw [finFunctionFinEquiv_apply] at e
    show m ≤ (∑ b, (finFunctionFinEquiv.symm ((finCongr h).symm y) b).val * 256 ^ b.val) % 2 ^ bits
    rw [e]
    exact hy'

theorem log2_q : (q).log2 = 22 := by
  rw [Nat.log2_eq_iff (by norm_num [q])]; norm_num [q]
theorem log2_P : (Moulin.P).log2 = 43 := by
  rw [Nat.log2_eq_iff (by norm_num [Moulin.P])]; norm_num [Moulin.P]
theorem len_kept (m bits w : ℕ) (U : Fin nWords → Fin w → Fin 256) :
    (keptOf m bits w U).length = #{i | wordOf bits w (U i) < m} := by
  unfold keptOf
  have hu : (univ : Finset (Fin nWords)) = (List.finRange nWords).toFinset := by ext i; simp
  rw [List.filter_map, List.length_map, hu, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter]
  simp

theorem union_count {N : ℕ} {X : Type} [Fintype X] [DecidableEq X] (bad : Finset X) (R : ℕ) (E : Finset (Fin N → X))
    (hE : ∀ U ∈ E, R ≤ #{i | U i ∈ bad}) : #E ≤ N.choose R * (#bad ^ R * Fintype.card X ^ (N - R)) := by
  let t (S : Finset (Fin N)) (i : Fin N) : Finset X := if i ∈ S then bad else univ
  have sub : E ⊆ (powersetCard R univ).biUnion fun S => Fintype.piFinset (t S) := by
    intro U hU
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (hE U hU)
    refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hSc⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    show U i ∈ (if i ∈ S then bad else univ)
    split_ifs with hi
    · exact (mem_filter.1 (hS hi)).2
    · exact mem_univ _
  have cardS : ∀ S ∈ powersetCard R (univ : Finset (Fin N)), #(Fintype.piFinset (t S)) = #bad ^ R * Fintype.card X ^ (N - R) := by
    intro S hS
    have hSc := (mem_powersetCard.1 hS).2
    rw [Fintype.card_piFinset]
    have e : ∀ i, #(t S i) = if i ∈ S then #bad else Fintype.card X := fun i => by
      show #(if i ∈ S then bad else univ) = _
      split_ifs <;> simp
    simp only [e]
    rw [Finset.prod_ite, prod_const, prod_const]
    have h1 : (univ.filter fun i : Fin N => i ∈ S) = S := by ext i; simp
    have h2 : (univ.filter fun i : Fin N => ¬ i ∈ S) = Sᶜ := by ext i; simp
    simp only [h1, h2, card_compl, Fintype.card_fin, hSc]
  calc #E ≤ #((powersetCard R univ).biUnion fun S => Fintype.piFinset (t S)) := card_le_card sub
    _ ≤ ∑ S ∈ powersetCard R univ, #(Fintype.piFinset (t S)) := card_biUnion_le
    _ = N.choose R * (#bad ^ R * Fintype.card X ^ (N - R)) := by
      rw [sum_congr rfl cardS, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

set_option exponentiation.threshold 3100 in
theorem union_arith {N R D a b x : ℕ} (e : 3 * R = N + D) (hD : 3000 ≤ D) (hR : R ≤ N)
    (h1 : a ≤ N.choose R * (b ^ R * x ^ (N - R))) (h2 : 8 * b ≤ x) : a * 2 ^ 3000 ≤ x ^ N := by
  have c : N.choose R ≤ 2 ^ N := Nat.choose_le_two_pow N R
  have s1 : a * 8 ^ R ≤ 2 ^ N * x ^ N := by
    calc a * 8 ^ R ≤ N.choose R * (b ^ R * x ^ (N - R)) * 8 ^ R := Nat.mul_le_mul_right _ h1
      _ = N.choose R * ((8 * b) ^ R * x ^ (N - R)) := by rw [mul_pow]; ring
      _ ≤ 2 ^ N * (x ^ R * x ^ (N - R)) := Nat.mul_le_mul c (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 R))
      _ = 2 ^ N * x ^ N := by rw [← pow_add, Nat.add_sub_cancel' hR]
  have s2 : (8 : ℕ) ^ R = 2 ^ N * 2 ^ D := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, e, pow_add]
  rw [s2, ← mul_assoc, mul_comm a, mul_assoc] at s1
  have s3 : a * 2 ^ D ≤ x ^ N := Nat.le_of_mul_le_mul_left s1 (by positivity)
  exact (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by norm_num) hD)).trans s3

theorem three_R : 3 * (2 ^ 21 + 1025) = nWords + (2 ^ 21 + 2051) := by norm_num [nWords]
theorem R_le : 2 ^ 21 + 1025 ≤ nWords := by norm_num [nWords]

set_option exponentiation.threshold 3100 in
set_option linter.constructorNameAsVariable false in
theorem spent_count (w bits m : ℕ) (hbad : 8 * #{B : Fin w → Fin 256 | m ≤ wordOf bits w B} ≤ 256 ^ w) :
    #{U : Fin nWords → Fin w → Fin 256 | (keptOf m bits w U).length < 2 ^ 21} * 2 ^ 3000 ≤ (256 ^ w) ^ nWords := by
  have hE : ∀ U ∈ (univ.filter fun U : Fin nWords → Fin w → Fin 256 => (keptOf m bits w U).length < 2 ^ 21),
      2 ^ 21 + 1025 ≤ #{i | U i ∈ (univ.filter fun B : Fin w → Fin 256 => m ≤ wordOf bits w B)} := by
    intro U hU
    rw [mem_filter, len_kept] at hU
    have e1 : (univ.filter fun i => U i ∈ (univ.filter fun B : Fin w → Fin 256 => m ≤ wordOf bits w B)) =
        univ.filter fun i => ¬ wordOf bits w (U i) < m := by ext i; simp
    rw [e1, Finset.filter_not, card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin]
    have : #{i | wordOf bits w (U i) < m} < 2 ^ 21 := hU.2
    generalize #{i | wordOf bits w (U i) < m} = c at this ⊢
    have hn : nWords = 2 ^ 22 + 1024 := rfl
    rw [hn]
    omega
  have u := union_count _ (2 ^ 21 + 1025) _ hE
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at u
  exact union_arith (D := 2 ^ 21 + 2051) three_R (by norm_num) R_le u hbad

theorem spent_of (m w bits K : ℕ) (hw : w * nWords ≤ 2 ^ 25) (hb : w = (m.log2 + 1 + 7) / 8) (hbits : bits = m.log2 + 1)
    (hK : 256 ^ w = K * 2 ^ bits) (h8 : 8 * (K * (2 ^ bits - m)) ≤ 256 ^ w) :
    (unif Stream).toOuterMeasure {s | s.Spent m} ≤ .ofReal (1 / 2 ^ 3000) := by
  have E : {s : Stream | s.Spent m} = words w hw ⁻¹' {U | (keptOf m bits w U).length < 2 ^ 21} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Stream.Spent, kept_eq m w hw hb, hbits]
  have c := spent_count w bits m (by rw [card_bad w bits m K hK]; exact h8)
  have hC : Fintype.card (Fin nWords → Fin w → Fin 256) = (256 ^ w) ^ nWords := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have C0 : (256 ^ w) ^ nWords ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  rw [E, ← PMF.toOuterMeasure_map_apply, words_law, PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype, hC]
  simp only [Set.mem_ofPred_eq]
  generalize #{U : Fin nWords → Fin w → Fin 256 | (keptOf m bits w U).length < 2 ^ 21} = a at c ⊢
  generalize (256 ^ w) ^ nWords = C at c C0 ⊢
  have key : (a : ℝ≥0∞) * 2 ^ 3000 ≤ C := by exact_mod_cast c
  have p0 : (2 : ℝ≥0∞) ^ 3000 ≠ 0 := pow_ne_zero _ two_ne_zero
  have pt : (2 : ℝ≥0∞) ^ 3000 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have b0 : (C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 C0
  have bt : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have r : ENNReal.ofReal (1 / 2 ^ 3000) = 1 / 2 ^ 3000 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
  refine le_of_le_of_eq ?_ r.symm
  generalize (2 : ℝ≥0∞) ^ 3000 = T at p0 pt key ⊢
  refine (ENNReal.div_le_iff b0 bt).2 ?_
  calc (a : ℝ≥0∞) = (a : ℝ≥0∞) * T / T := (ENNReal.mul_div_cancel_right p0 pt).symm
    _ ≤ (C : ℝ≥0∞) / T := ENNReal.div_le_div_right key _
    _ = 1 / T * (C : ℝ≥0∞) := by rw [ENNReal.div_eq_inv_mul, one_div]
theorem spent_rare : SpentRare := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact spent_of Moulin.P 6 44 16 (by norm_num [nWords]) (by rw [log2_P]) (by rw [log2_P]) (by norm_num)
      (by norm_num [Moulin.P])
  · exact spent_of q 3 23 2 (by norm_num [nWords]) (by rw [log2_q]) (by rw [log2_q]) (by norm_num)
      (by norm_num [q])
end MoulinMajority.Byte
