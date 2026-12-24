import Refine.MoulinMajorityFull.Proof.ClaimSpec
import Refine.MoulinMajorityFull.Proof.ClaimStopsNum
import MoulinMajority.Proof.ByteSpent
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Byte
open Moulin.Engine (nth)
open scoped ENNReal

theorem spent_arith (a b x n R N : ℕ) (hR : R ≤ N) (h1 : a ≤ n.choose R * (b ^ R * x ^ (N - R))) (h2 : 8 * b ≤ x) :
    a * 8 ^ R ≤ 2 ^ n * x ^ N := by
  have c : n.choose R ≤ 2 ^ n := Nat.choose_le_two_pow n R
  calc a * 8 ^ R ≤ n.choose R * (b ^ R * x ^ (N - R)) * 8 ^ R := Nat.mul_le_mul_right _ h1
    _ = n.choose R * ((8 * b) ^ R * x ^ (N - R)) := by rw [mul_pow]; ring
    _ ≤ 2 ^ n * (x ^ R * x ^ (N - R)) := Nat.mul_le_mul c (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 R))
    _ = 2 ^ n * x ^ N := by rw [← pow_add, Nat.add_sub_cancel' hR]
theorem len_kept_below (m bits w n : ℕ) (U : Fin nWords → Fin w → Fin 256) :
    ((keptOf m bits w U).filter fun x => decide (x.2 < n)).length = #{i | wordOf bits w (U i) < m ∧ i.val < n} := by
  unfold keptOf
  rw [List.filter_filter, List.filter_map, List.length_map]
  have hu : (univ : Finset (Fin nWords)) = (List.finRange nWords).toFinset := by ext i; simp
  rw [hu, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp only [List.mem_toFinset, List.mem_finRange, true_and, mem_filter, Function.comp_apply, Bool.and_eq_true,
    decide_eq_true_eq]
  exact and_comm

theorem spent_code_count (m w bits D : ℕ) (hD : D ≤ 2 ^ 21) (h8 : 8 * #{B : Fin w → Fin 256 | m ≤ wordOf bits w B} ≤ 256 ^ w)
    (E : Finset (Fin nWords → Fin w → Fin 256))
    (hE : ∀ U ∈ E, ∃ c < D, #{i | wordOf bits w (U i) < m ∧ i.val < 2 * c + 1024} < c) :
    #E * 2 ^ (21 + 2030) ≤ D * (256 ^ w) ^ nWords := by
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset (Fin w → Fin 256), bad = univ.filter fun B => m ≤ wordOf bits w B := ⟨_, rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : ℕ → Finset (Fin nWords), ∀ c, Pl c = univ.filter fun i => i.val < 2 * c + 1024 := ⟨_, fun _ => rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ Ec : ℕ → Finset (Fin nWords → Fin w → Fin 256),
      ∀ c, Ec c = E.filter fun U => c + 1025 ≤ #{i ∈ Pl c | U i ∈ bad} := ⟨_, fun _ => rfl⟩
  rw [← hbad] at h8
  have hN : ∀ c < D, 2 * c + 1024 ≤ nWords := fun c hc => by norm_num [nWords] at hD ⊢; omega
  have sub : E ⊆ (range D).biUnion Ec := by
    intro U hU
    obtain ⟨c, hc, hl⟩ := hE U hU
    refine mem_biUnion.2 ⟨c, mem_range.2 hc, ?_⟩
    rw [hEc]
    refine mem_filter.2 ⟨hU, ?_⟩
    have hn : #(Pl c) = 2 * c + 1024 := by rw [hPl]; exact card_below nWords _ (hN c hc)
    have split := Finset.card_filter_add_card_filter_not (s := Pl c) (fun i => U i ∈ bad)
    have e : (Pl c).filter (fun i => ¬ U i ∈ bad) = univ.filter fun i => wordOf bits w (U i) < m ∧ i.val < 2 * c + 1024 := by
      ext i; simp only [hPl, hbad, mem_filter, mem_univ, true_and, not_le]; exact and_comm
    rw [e, hn] at split
    omega
  have each : ∀ c ∈ range D, #(Ec c) * 2 ^ (21 + 2030) ≤ (256 ^ w) ^ nWords := by
    intro c hc
    have hn : #(Pl c) = 2 * c + 1024 := by rw [hPl]; exact card_below nWords _ (hN c (mem_range.1 hc))
    have hR : c + 1025 ≤ nWords := by have := mem_range.1 hc; norm_num [nWords] at hD ⊢; omega
    have u := union_placed (Pl c) bad (c + 1025) (Ec c) fun U hU => by rw [hEc] at hU; exact (mem_filter.1 hU).2
    simp only [hn, Fintype.card_fun, Fintype.card_fin] at u
    have a := spent_arith _ _ _ _ _ nWords hR u h8
    have e8 : (8 : ℕ) ^ (c + 1025) = 2 ^ (2 * c + 1024) * 2 ^ (c + 2051) := by
      have ex : 3 * (c + 1025) = 2 * c + 1024 + (c + 2051) := by omega
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul, ex, pow_add]
    rw [e8, ← mul_assoc, mul_comm (#(Ec c)), mul_assoc] at a
    have a' := Nat.le_of_mul_le_mul_left a (by positivity)
    have le : 21 + 2030 ≤ c + 2051 := by omega
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) le)) a'
  calc #E * 2 ^ (21 + 2030) ≤ (∑ c ∈ range D, #(Ec c)) * 2 ^ (21 + 2030) :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ c ∈ range D, #(Ec c) * 2 ^ (21 + 2030) := by rw [sum_mul]
    _ ≤ ∑ c ∈ range D, (256 ^ w) ^ nWords := sum_le_sum each
    _ = D * (256 ^ w) ^ nWords := by rw [sum_const, card_range, smul_eq_mul]

theorem spent_code_kept (m w bits : ℕ) (h8 : 8 * #{B : Fin w → Fin 256 | m ≤ wordOf bits w B} ≤ 256 ^ w)
    (E : Finset (Fin nWords → Fin w → Fin 256))
    (hE : ∀ U ∈ E, ∃ c < 2 ^ 21, ((keptOf m bits w U).filter fun x => decide (x.2 < 2 * c + 1024)).length < c) :
    #E * 2 ^ 2030 ≤ (256 ^ w) ^ nWords := by
  have t := spent_code_count m w bits (2 ^ 21) le_rfl h8 E fun U hU => by
    obtain ⟨c, hc, hl⟩ := hE U hU
    exact ⟨c, hc, by rwa [len_kept_below] at hl⟩
  rw [pow_add, ← mul_assoc, mul_comm (#E), mul_assoc] at t
  exact Nat.le_of_mul_le_mul_left t (by positivity)

set_option linter.constructorNameAsVariable false in
theorem spent_code (m w bits K : ℕ) (hw : w * nWords ≤ 2 ^ 25) (hb : w = (m.log2 + 1 + 7) / 8) (hbits : bits = m.log2 + 1)
    (hK : 256 ^ w = K * 2 ^ bits) (h8 : 8 * (K * (2 ^ bits - m)) ≤ 256 ^ w) : spentChance m ≤ 1 / 2 ^ 2000 := by
  unfold spentChance
  let E' : Set (Fin nWords → Fin w → Fin 256) :=
    {U | ∃ c < 2 ^ 21, ((keptOf m bits w U).filter fun x => decide (x.2 < 2 * c + 1024)).length < c}
  have hE : {s : MoulinMajority.Stream | ∃ c < 2 ^ 21, ((s.kept m 0).filter fun x => x.2 < 2 * c + 1024).length < c} = Byte.words w hw ⁻¹' E' := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E', kept_eq m w hw hb, hbits]
  rw [hE, ← PMF.toOuterMeasure_map_apply, Byte.words_law]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (unif_le E' 2030 ?_) ?_)
  · simp only [Fintype.card_fun, Fintype.card_fin]
    generalize (univ : Finset (Fin nWords → Fin w → Fin 256)) = S
    exact spent_code_kept m w bits (by rw [card_bad w bits m K hK]; exact h8) _ fun U hU => (mem_filter.1 hU).2
  · exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
theorem spentChance_le (m : ℕ) (hm : m = Moulin.P ∨ m = q) : spentChance m ≤ 1 / 2 ^ 2000 := by
  rcases hm with rfl | rfl
  · exact spent_code Moulin.P 6 44 16 (by norm_num [nWords]) (by rw [log2_P]) (by rw [log2_P]) (by norm_num)
      (by norm_num [Moulin.P])
  · exact spent_code q 3 23 2 (by norm_num [nWords]) (by rw [log2_q]) (by rw [log2_q]) (by norm_num)
      (by norm_num [q])

end Refine.MoulinMajorityFull
