import Shared.Games.Signatures.BytesOne
/-! # The bytes of a hint

A hint with at most 55 marks has 61 bytes that HintBitUnpack (Algorithm 21 of FIPS 204) reads back. The bytes list the
marked places of the six polynomials in rising order, with zeros up to 55 bytes, and then the count of marks up to the
end of each polynomial. -/
open Common

noncomputable section
namespace Shared.Games.Strong
open Classical Finset Function

namespace HintBytes

theorem lt_iff_lt_countP' : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ (x j : ℕ) (hj : j < l.length),
    l[j] < x ↔ j < l.countP (fun a => decide (a < x))
  | [], _, _, _, hj => absurd hj (by simp)
  | a :: t, hp, x, j, hj => by
    rw [List.pairwise_cons] at hp
    have zero : ¬ a < x → t.countP (fun a => decide (a < x)) = 0 := fun ha => by
      rw [List.countP_eq_zero]; intro b hb; have := hp.1 b hb; simp only [decide_eq_true_eq]; omega
    rw [List.countP_cons]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      by_cases ha : a < x
      · simp [ha]
      · simp [ha, zero ha]
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hj' : j < t.length := by simpa using hj
      have ih := lt_iff_lt_countP' t hp.2 x j hj'
      by_cases ha : a < x
      · simp only [ha, decide_true, if_true]; omega
      · have : ¬ t[j] < x := by have := hp.1 t[j] (List.getElem_mem _); omega
        simp only [ha, decide_false, Bool.false_eq_true, if_false, zero ha, this, false_iff]; omega

variable (h : Vec 6 Bool)

/-- The marked places, as rising indices into the six polynomials. -/
def places' : List ℕ := ((List.finRange (6 * 256)).filter fun c => h c).map Fin.val

theorem places_sorted' : (places' h).Pairwise (· < ·) := by
  unfold places'
  rw [List.pairwise_map]
  exact (List.pairwise_lt_finRange _).filter _

theorem mem_places' (c : Fin (6 * 256)) : c.val ∈ places' h ↔ h c = true := by
  simp only [places', List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨d, hd, e⟩; rwa [← Fin.ext e]
  · intro hc; exact ⟨c, hc, rfl⟩

theorem places_lt' {x : ℕ} (hx : x ∈ places' h) : x < 1536 := by
  simp only [places', List.mem_map] at hx
  obtain ⟨d, -, rfl⟩ := hx
  exact d.isLt

theorem length_places' : (places' h).length = #{i | h i} := by
  simp only [places', List.length_map]
  rw [← List.countP_eq_length_filter]
  simp [Finset.card, Fin.univ_def, Finset.filter_val, List.countP_eq_length_filter]

/-- Byte j of the 61, for the list P of marked places. -/
def cell' (P : List ℕ) (j : Fin 61) : Fin 256 :=
  if j.val < 55 then Fin.ofNat 256 (P.getD j.val 0 % 256)
  else Fin.ofNat 256 (P.countP fun a => decide (a < 256 * (j.val - 55 + 1)))
/-- The 61 bytes. -/
def bytes' (P : List ℕ) : Bytes := List.ofFn (cell' P)

theorem byte_bytes' (P : List ℕ) {j : ℕ} (hj : j < 61) : byte' (bytes' P) j = (cell' P ⟨j, hj⟩).val := by
  unfold byte' bytes'
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]

theorem bytes_spec' (P : List ℕ) (sorted : P.Pairwise (· < ·)) (small : ∀ a ∈ P, a < 1536) (hlen : P.length ≤ 55) :
    Tests' (bytes' P) true true ∧ ∀ c : Fin (6 * 256), marks' (bytes' P) c = true ↔ c.val ∈ P := by
  have key := lt_iff_lt_countP' P sorted
  have cntle : ∀ x, P.countP (fun a => decide (a < x)) ≤ P.length := fun x => List.countP_le_length
  have cntall : P.countP (fun a => decide (a < 1536)) = P.length := by
    rw [List.countP_eq_length]; intro a ha; simpa using small a ha
  have low : ∀ j (_ : j < 55) (hl : j < P.length), byte' (bytes' P) j = P[j] % 256 := by
    intro j hj hl
    rw [byte_bytes' P (by omega)]
    simp only [cell', if_pos hj, Fin.val_ofNat, Nat.mod_mod, List.getD_eq_getElem _ _ hl]
  have zero : ∀ j (_ : j < 55), P.length ≤ j → byte' (bytes' P) j = 0 := by
    intro j hj hl
    rw [byte_bytes' P (by omega)]
    simp only [cell', if_pos hj, Fin.val_ofNat, List.getD_eq_default _ _ hl]
  have last : ∀ i < 6, lastH' (bytes' P) i = P.countP (fun a => decide (a < 256 * (i + 1))) := by
    intro i hi
    unfold lastH'
    rw [byte_bytes' P (by omega)]
    simp only [cell', show ¬ (55 + i < 55) by omega, if_false, Fin.val_ofNat, show 55 + i - 55 = i by omega]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (cntle _) (by omega))
  have first : ∀ i < 6, firstH' (bytes' P) i = P.countP (fun a => decide (a < 256 * i)) := by
    intro i hi
    unfold firstH'
    split
    · rename_i h0; simp [h0]
    · rw [last (i - 1) (by omega), show i - 1 + 1 = i by omega]
  refine ⟨⟨fun i hi => ?_, fun _ i hi j h1 h2 => ?_, fun _ j h1 h2 => ?_⟩, fun c => ?_⟩
  · rw [first i hi, last i hi]
    exact ⟨List.countP_mono_left fun a _ ha => by simp only [decide_eq_true_eq] at ha ⊢; omega,
      (cntle _).trans hlen⟩
  · rw [first i hi] at h1
    rw [last i hi] at h2
    have jl : j < P.length := lt_of_lt_of_le h2 (cntle _)
    have jl' : j - 1 < P.length := by omega
    have a1 := (key (256 * i) (j - 1) jl').not.2 (by omega)
    have a2 := (key (256 * (i + 1)) j jl).2 h2
    have a5 : P[j - 1] < P[j] := List.pairwise_iff_getElem.1 sorted (j - 1) j jl' jl (by omega)
    rw [low (j - 1) (by omega) jl', low j (by omega) jl]
    omega
  · rw [last 5 (by norm_num), show 256 * (5 + 1) = 1536 by norm_num, cntall] at h1
    exact zero j h2 h1
  · have hd : c.divNat.val < 6 := c.divNat.isLt
    have hm : c.modNat.val < 256 := c.modNat.isLt
    have hc : c.val = 256 * c.divNat.val + c.modNat.val := by
      simp only [Fin.coe_divNat, Fin.coe_modNat]; omega
    simp only [marks', first _ hd, last _ hd, decide_eq_true_iff]
    constructor
    · rintro ⟨j, h1, h2, e⟩
      have jl : j < P.length := lt_of_lt_of_le h2 (cntle _)
      have a1 := (key _ j jl).not.2 (not_lt.2 h1)
      have a2 := (key _ j jl).2 h2
      rw [low j (by omega) jl] at e
      have : P[j] = c.val := by omega
      rw [← this]
      exact List.getElem_mem _
    · intro hmem
      obtain ⟨j, jl, e⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨j, ?_, (key _ j jl).1 (by omega), ?_⟩
      · exact not_lt.1 fun h' => absurd ((key _ j jl).2 h') (by omega)
      · rw [low j (by omega) jl, e]; omega

end HintBytes

end Shared.Games.Strong
