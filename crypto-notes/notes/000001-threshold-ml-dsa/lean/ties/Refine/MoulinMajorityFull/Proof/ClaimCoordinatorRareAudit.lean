import Refine.MoulinMajorityFull.Proof.ClaimSpec
import Refine.MoulinMajorityFull.Proof.ClaimStopsNum
import MoulinMajority.Proof.ByteSpent
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Byte
open Moulin.Engine (nth)
open scoped ENNReal

theorem hw1 : 1 * nWords ≤ 2 ^ 25 := by norm_num [nWords]
theorem width_one {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 255) : (m.log2 + 1 + 7) / 8 = 1 := by
  have : m.log2 < 8 := (Nat.log2_lt (by omega)).2 (by omega)
  omega
theorem integer_read_one (s : MoulinMajority.Stream) (p : ℕ) (hp : p < 2 ^ 25) : integer (s.read p 1) = (s ⟨p, hp⟩).val := by
  simp [Stream.read, integer, nth_of_lt s hp]
theorem keptIn_index {s : MoulinMajority.Stream} {m start n : ℕ} {x : ℕ × ℕ} (h : x ∈ s.keptIn' m start n) : x.2 < n := by
  unfold Stream.keptIn' at h
  obtain ⟨hx, -⟩ := List.mem_filter.1 h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact List.mem_range.1 hi
theorem refused_of {s : MoulinMajority.Stream} {m start : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 255) (h : ¬ s.Unspent' m start 1) :
    ∀ i < 1026, m ≤ integer (s.read (start + i) 1) % 2 ^ (m.log2 + 1) := by
  intro i hi
  unfold Stream.Unspent' Stream.keptIn' at h
  simp only [width_one hm hm', one_mul] at h
  have e := List.length_eq_zero_iff.1 (by omega : (((List.range (2 * 1 + 1024)).map fun i =>
    (integer (s.read (start + i) 1) % 2 ^ (m.log2 + 1), i)).filter (·.1 < m)).length = 0)
  have := List.filter_eq_nil_iff.1 e (integer (s.read (start + i) 1) % 2 ^ (m.log2 + 1), i)
    (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
  simpa using this
theorem head_lt {s : MoulinMajority.Stream} {m start : ℕ} (h : s.Unspent' m start 1) : ((s.kept m start).headD 0).2 < 1026 := by
  unfold Stream.Unspent' at h
  have hp := keptIn_prefix (g := s) (m := m) (start := start) (show 2 * 1 + 1024 ≤ 2 ^ 22 + 1024 by norm_num)
  rw [Stream.kept_eq_in']
  obtain ⟨t, ht⟩ := hp
  cases hl : s.keptIn' m start (2 * 1 + 1024) with
  | nil => rw [hl] at h; simp at h
  | cons a l =>
    rw [← ht, hl]
    have := keptIn_index (show a ∈ s.keptIn' m start (2 * 1 + 1024) by rw [hl]; exact List.mem_cons_self ..)
    simpa using this
theorem not_served (s : MoulinMajority.Stream) : ∀ k m start, k < m → m ≤ 255 → ¬ Audit.Served s k m start →
    ∃ j < k, ∃ st ≤ start + 1026 * j, ∀ i < 1026, m - j ≤ integer (s.read (st + i) 1) % 2 ^ ((m - j).log2 + 1)
  | 0, _, _, _, _, h => absurd trivial h
  | k + 1, m, start, hk, hm, h => by
    simp only [Audit.Served, not_and] at h
    by_cases hu : s.Unspent' m start 1
    · obtain ⟨j, hj, st, hst, hr⟩ := not_served s k (m - 1) _ (by omega) (by omega) (h hu)
      have hl := head_lt hu
      refine ⟨j + 1, by omega, st, by omega, fun i hi => ?_⟩
      have e : m - (j + 1) = m - 1 - j := by omega
      rw [e]; exact hr i hi
    · exact ⟨0, by omega, start, by omega, fun i hi => by simpa using refused_of (by omega) hm hu i hi⟩

def RefusedRun {N : ℕ} (m st : ℕ) (U : Fin N → Fin 1 → Fin 256) : Prop :=
  ∀ i : Fin N, st ≤ i.val → i.val < st + 1026 → m ≤ wordOf (m.log2 + 1) 1 (U i)
theorem wordOf_one (bits : ℕ) (B : Fin 1 → Fin 256) : wordOf bits 1 B = (B 0).val % 2 ^ bits := by
  simp [wordOf]
theorem words_one (s : MoulinMajority.Stream) (i : Fin nWords) (h : i.val < 2 ^ 25) : Byte.words 1 hw1 s i 0 = s ⟨i.val, h⟩ := by
  simp only [Byte.words]; congr 1; ext; simp
theorem run_words (s : MoulinMajority.Stream) (m st : ℕ) (h : ∀ i < 1026, m ≤ integer (s.read (st + i) 1) % 2 ^ (m.log2 + 1)) :
    RefusedRun m st (Byte.words 1 hw1 s) := by
  intro i h1 h2
  have hi : i.val < 2 ^ 25 := by have := i.2; norm_num [nWords] at this ⊢; omega
  have := h (i.val - st) (by omega)
  rw [show st + (i.val - st) = i.val by omega, integer_read_one s i.val hi] at this
  rw [wordOf_one, words_one s i hi]; exact this
theorem bad_half {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 255) :
    2 * #{B : Fin 1 → Fin 256 | m ≤ wordOf (m.log2 + 1) 1 B} ≤ 256 := by
  have hl : m.log2 < 8 := (Nat.log2_lt (by omega)).2 (by omega)
  have hK : 256 ^ 1 = 2 ^ (8 - (m.log2 + 1)) * 2 ^ (m.log2 + 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]; norm_num
  rw [card_bad 1 (m.log2 + 1) m _ hK]
  have hlow : 2 ^ m.log2 ≤ m := Nat.log2_self_le (by omega)
  have e : 2 ^ (m.log2 + 1) = 2 * 2 ^ m.log2 := by rw [pow_succ]; ring
  have h2 : 2 * (2 ^ (m.log2 + 1) - m) ≤ 2 ^ (m.log2 + 1) := by omega
  calc 2 * (2 ^ (8 - (m.log2 + 1)) * (2 ^ (m.log2 + 1) - m)) = 2 ^ (8 - (m.log2 + 1)) * (2 * (2 ^ (m.log2 + 1) - m)) := by ring
    _ ≤ 2 ^ (8 - (m.log2 + 1)) * 2 ^ (m.log2 + 1) := Nat.mul_le_mul_left _ h2
    _ = 256 := by rw [← hK]; norm_num
theorem card_window (st n N : ℕ) (h : st + n ≤ N) : #(univ.filter fun i : Fin N => st ≤ i.val ∧ i.val < st + n) = n := by
  have e : (univ.filter fun i : Fin N => st ≤ i.val ∧ i.val < st + n).map Fin.valEmbedding = Finset.Ico st (st + n) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico]; omega
theorem run_count_gen (N st : ℕ) (hst : st + 1026 ≤ N) (bad : Finset (Fin 1 → Fin 256)) (hb : 2 * #bad ≤ 256)
    (E : Finset (Fin N → Fin 1 → Fin 256)) (hE : ∀ U ∈ E, ∀ i : Fin N, st ≤ i.val → i.val < st + 1026 → U i ∈ bad) :
    #E * 2 ^ 1026 ≤ 256 ^ N := by
  obtain ⟨Pl, hPl⟩ : ∃ Pl : Finset (Fin N), Pl = univ.filter fun i => st ≤ i.val ∧ i.val < st + 1026 := ⟨_, rfl⟩
  have cPl : #Pl = 1026 := by rw [hPl]; exact card_window st 1026 N hst
  have u := union_placed Pl bad 1026 E fun U hU => by
    have : Pl.filter (fun i => U i ∈ bad) = Pl := Finset.filter_true_of_mem fun i hi => by
      rw [hPl] at hi; exact hE U hU i (mem_filter.1 hi).2.1 (mem_filter.1 hi).2.2
    rw [this, cPl]
  rw [cPl, Nat.choose_self, one_mul] at u
  simp only [Fintype.card_fun, Fintype.card_fin, pow_one] at u
  calc #E * 2 ^ 1026 ≤ (#bad ^ 1026 * 256 ^ (N - 1026)) * 2 ^ 1026 := Nat.mul_le_mul_right _ u
    _ = (2 * #bad) ^ 1026 * 256 ^ (N - 1026) := by rw [mul_pow]; ring
    _ ≤ 256 ^ 1026 * 256 ^ (N - 1026) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
    _ = 256 ^ N := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
theorem union_count {ι X : Type} [DecidableEq X] (S : Finset ι) (F : ι → Finset X) (E : Finset X) (hsub : E ⊆ S.biUnion F)
    (C T : ℕ) (h : ∀ p ∈ S, #(F p) * 2 ^ T ≤ C) : #E * 2 ^ T ≤ #S * C := by
  calc #E * 2 ^ T ≤ (∑ p ∈ S, #(F p)) * 2 ^ T := Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ p ∈ S, #(F p) * 2 ^ T := by rw [sum_mul]
    _ ≤ ∑ _p ∈ S, C := sum_le_sum h
    _ = #S * C := by rw [sum_const, smul_eq_mul]
set_option linter.constructorNameAsVariable false in
theorem runs_count (N : ℕ) (hN : 32833 + 1026 ≤ N) (E : Finset (Fin N → Fin 1 → Fin 256))
    (hE : ∀ U ∈ E, ∃ m ∈ Icc 2 64, ∃ st ∈ range 32833, RefusedRun m st U) : #E * 2 ^ 1005 ≤ 256 ^ N := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = Icc 2 64 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = range 32833 := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : Finset (ℕ × ℕ), S = A ×ˢ B := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F : ℕ × ℕ → Finset (Fin N → Fin 1 → Fin 256), F = fun p => E.filter fun U => RefusedRun p.1 p.2 U :=
    ⟨_, rfl⟩
  have hsub : E ⊆ S.biUnion F := by
    intro U hU
    obtain ⟨m, hm, st, hst, hr⟩ := hE U hU
    refine mem_biUnion.2 ⟨(m, st), ?_, ?_⟩
    · rw [hSd]; exact mem_product.2 ⟨hA ▸ hm, hB ▸ hst⟩
    · rw [hFd]; exact mem_filter.2 ⟨hU, hr⟩
  have hF : ∀ p ∈ S, #(F p) * 2 ^ 1026 ≤ 256 ^ N := by
    intro p hp
    rw [hSd] at hp
    obtain ⟨hm, hst⟩ := mem_product.1 hp
    rw [hA] at hm
    rw [hB] at hst
    have hm' := mem_Icc.1 hm
    have hst' := mem_range.1 hst
    refine run_count_gen N p.2 (by omega) (univ.filter fun B => p.1 ≤ wordOf (p.1.log2 + 1) 1 B)
      (bad_half (by omega) (by omega)) (F p) ?_
    intro U hU i h1 h2
    rw [hFd] at hU
    have hr : RefusedRun p.1 p.2 U := (mem_filter.1 hU).2
    have hb : p.1 ≤ wordOf (p.1.log2 + 1) 1 (U i) := hr i h1 h2
    simp only [mem_filter, mem_univ, true_and]
    exact hb
  have hS : #S = 63 * 32833 := by rw [hSd, card_product, hA, hB, Nat.card_Icc, card_range]
  have hu := union_count S F E hsub (256 ^ N) 1026 hF
  rw [hS] at hu
  have h21 : 63 * 32833 ≤ 2 ^ 21 := by norm_num
  have key : #E * 2 ^ 1005 * 2 ^ 21 ≤ 256 ^ N * 2 ^ 21 := by
    calc #E * 2 ^ 1005 * 2 ^ 21 = #E * 2 ^ 1026 := by rw [mul_assoc, ← pow_add]
      _ ≤ 63 * 32833 * 256 ^ N := hu
      _ ≤ 2 ^ 21 * 256 ^ N := Nat.mul_le_mul_right _ h21
      _ = 256 ^ N * 2 ^ 21 := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)
set_option linter.constructorNameAsVariable false in
theorem auditChance_le : auditChance ≤ 1 / 2 ^ 1000 := by
  unfold auditChance
  let E : Set (Fin nWords → Fin 1 → Fin 256) := {U | ∃ m ∈ Icc 2 64, ∃ st ∈ range 32833, RefusedRun m st U}
  have sub : {s : MoulinMajority.Stream | AuditSpent s} ⊆ Byte.words 1 hw1 ⁻¹' E := by
    rintro s ⟨T, K, hT1, hT, hK, hs⟩
    have hK1 : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with h0 | h0
      · subst h0; exact absurd trivial hs
      · exact h0
    obtain ⟨j, hj, st, hst, hr⟩ := not_served s K (T + K) 0 (by omega) (by omega) hs
    exact ⟨T + K - j, mem_Icc.2 ⟨by omega, by omega⟩, st, mem_range.2 (by omega), run_words s _ st fun i hi => by simpa using hr i hi⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure {s | AuditSpent s}
      ≤ (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure (Byte.words 1 hw1 ⁻¹' E) := MeasureTheory.measure_mono sub
    _ = ((PMF.uniformOfFintype MoulinMajority.Stream).map (Byte.words 1 hw1)).toOuterMeasure E := (PMF.toOuterMeasure_map_apply _ _ _).symm
    _ = (PMF.uniformOfFintype (Fin nWords → Fin 1 → Fin 256)).toOuterMeasure E := by rw [Byte.words_law]
    _ ≤ ENNReal.ofReal (1 / 2 ^ 1005) := unif_le E 1005 (by
        simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
        generalize (univ : Finset (Fin nWords → Fin 1 → Fin 256)) = S
        exact runs_count nWords (by norm_num [nWords]) _ fun U hU => (mem_filter.1 hU).2)
    _ ≤ ENNReal.ofReal (1 / 2 ^ 1000) :=
        ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
end Refine.MoulinMajorityFull
