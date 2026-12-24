import Rime.Proof.Lemmas.Sampler.BoundLe
import Rime.Proof.Lemmas.Sampler.SCertTable
import Rime.Proof.Lemmas.Sampler.WAllS

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

def chainTo : List (List ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => false
  | [r], lo, hi => r.2.1 == lo && r.2.2 == hi
  | r :: r' :: rs, lo, hi => r.2.1 == lo && chainTo (r' :: rs) r.2.2 hi

theorem chain_mem (num den : ℕ) : ∀ (R : List (List ℕ × ℕ × ℕ)) (lo hi : ℕ), chainTo R lo hi = true →
    lo * den ≤ num → num ≤ hi * den →
    ∃ r ∈ R, r.2.1 * den ≤ num ∧ (num < r.2.2 * den ∨ (r.2.2 = hi ∧ num ≤ r.2.2 * den))
  | [], _, _, h, _, _ => by simp [chainTo] at h
  | [r], lo, hi, h, h1, h2 => by
    simp only [chainTo, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨r, List.mem_singleton_self _, h.1 ▸ h1, Or.inr ⟨h.2, h.2 ▸ h2⟩⟩
  | r :: r' :: rs, lo, hi, h, h1, h2 => by
    simp only [chainTo, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hlt : num < r.2.2 * den
    · exact ⟨r, List.mem_cons_self, h.1 ▸ h1, Or.inl hlt⟩
    · obtain ⟨q, hq, hq'⟩ := chain_mem num den (r' :: rs) r.2.2 hi h.2 (by omega) h2
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

def lowBits (Vb l : ℕ) : ℕ :=
  ((List.range' 4 11).find? fun m => decide (theta m * (4 ^ l + 2) < Vb)).getD 14

def rowOK (r : List ℕ × ℕ × ℕ) : Bool :=
  r.1 == round0 ((List.range r.1.length).map (levelBits r.2.1 1)) &&
  r.1 == round0 ((List.range r.1.length).map (lowBits r.2.2)) &&
  (List.range r.1.length).all fun l => (List.range' 4 11).all fun k =>
    theta k * (4 ^ l + 2) != 496 * 4 ^ r.1.length

theorem table_rowOK : Cert.table.all rowOK = true := by decide +kernel

theorem table_chain : (List.range' 1 12).all (fun j =>
    chainTo (Cert.table.filter fun r => r.1.length == j) (496 * 4 ^ (j - 1)) (496 * 4 ^ j)) = true := by
  decide +kernel

theorem lowBits_le (num den Vb l : ℕ)
    (hk : ∀ k ∈ List.range' 4 11, theta k * (4 ^ l + 2) * den ≤ num → theta k * (4 ^ l + 2) < Vb) :
    lowBits Vb l ≤ levelBits num den l := by
  unfold levelBits lowBits
  cases hn : (List.range' 4 11).find? (fun m => decide (theta m * (4 ^ l + 2) * den ≤ num)) with
  | none =>
    simp only [Option.getD_none]
    cases ha : (List.range' 4 11).find? (fun m => decide (theta m * (4 ^ l + 2) < Vb)) with
    | none => simp
    | some i =>
      have := List.mem_of_find?_eq_some ha
      simp only [List.mem_range'_1] at this
      simp only [Option.getD_some]; omega
  | some i =>
    have hi := List.mem_of_find?_eq_some hn
    have hP := hk i hi (by simpa using List.find?_some hn)
    simp only [List.mem_range'_1] at hi
    simp only [Option.getD_some]
    cases ha : (List.range' 4 11).find? (fun m => decide (theta m * (4 ^ l + 2) < Vb)) with
    | none =>
      rw [List.find?_range'_eq_none] at ha
      have := ha i hi.1 hi.2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact absurd hP this
    | some t =>
      rw [List.find?_range'_eq_some] at ha
      obtain ⟨_, _, ha3⟩ := ha
      simp only [Option.getD_some]
      by_contra hc
      have := ha3 i hi.1 (Nat.not_le.1 hc)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this hP

theorem cover (num den : ℕ) (hden : 0 < den) (hlo : 496 * den < num) (hhi : num ≤ 496 * 4 ^ 12 * den) :
    ∃ r ∈ Cert.table, ladder num den = r.1 ∧ r.2.1 * den ≤ num ∧ num ≤ r.2.2 * den := by
  obtain ⟨hj12, hjhi, hjlo⟩ := WAll.ladderJ_spec num den hhi
  set j := ladderJ num den with hj
  have hj1 : 1 ≤ j := by
    by_contra h
    have h0 : j = 0 := by omega
    rw [h0] at hjhi
    omega
  have hc := List.all_eq_true.1 table_chain j (List.mem_range'_1.2 ⟨hj1, by omega⟩)
  have hlo' : 496 * 4 ^ (j - 1) * den ≤ num := (Nat.not_le.1 (hjlo (j - 1) (by omega))).le
  obtain ⟨r, hr, h1, h2⟩ := chain_mem num den _ _ _ hc hlo' hjhi
  rw [List.mem_filter] at hr
  have hlen : r.1.length = j := by simpa using hr.2
  have hok := List.all_eq_true.1 table_rowOK r hr.1
  unfold rowOK at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, List.all_eq_true, hlen] at hok
  obtain ⟨⟨hA, hB⟩, hC⟩ := hok
  refine ⟨r, hr.1, ?_, h1, h2.elim le_of_lt fun h => h.2⟩
  have hup : ∀ l < j, (ladder num den).getD l 0 ≤ r.1.getD l 0 := by
    intro l hl
    rw [hA, ladder_eq_round0, ← hj]
    exact round0_map_le _ _ j (fun i _ => levelBits_mono num den _ i h1) l hl
  have hdn : ∀ l < j, r.1.getD l 0 ≤ (ladder num den).getD l 0 := by
    intro l hl
    rw [hB, ladder_eq_round0, ← hj]
    refine round0_map_le _ _ j (fun i hi => lowBits_le num den _ i fun k hk hle => ?_) l hl
    rcases h2 with h2 | ⟨h2, h5⟩
    · exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hle h2)
    · have h4 := List.all_eq_true.1 (hC i (List.mem_range.2 hi)) k hk
      simp only [bne_iff_ne, ne_eq] at h4
      rw [← h2] at h4
      exact lt_of_le_of_ne (Nat.le_of_mul_le_mul_right (le_trans hle h5) hden) h4
  have hl1 : (ladder num den).length = j := WAll.ladder_length num den
  apply List.ext_getElem (by rw [hl1, hlen])
  intro l h1' h2'
  have e1 := hup l (hl1 ▸ h1')
  have e2 := hdn l (hl1 ▸ h1')
  rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ h2'] at e1 e2
  omega

end Rime.Lemmas.Sampler.S
