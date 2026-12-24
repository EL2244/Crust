import Aggregate.Circuit.Proof.Slot.Cap
import Aggregate.Circuit.Proof.Slot.Fips

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

def DecodeOk : Prop :=
  ∀ (z : ℕ → W) (c : Fin 256 → ℤ), (∀ x ∈ decodeAnds, x.Ok z) → outPairs sL.proj z = pairsOf c →
    ∀ n : Fin 256, posBit z n = decide (c n = 1) ∧ negBit z n = decide (c n = -1)

def CountOk : Prop := ∀ z : ℕ → W, (∀ x ∈ countAnds, x.Ok z) → hintCount z ≤ 55

theorem b3_split (z : ℕ → W) (h : ∀ x ∈ b3Ands, x.Ok z) :
    (∀ x ∈ decodeAnds, x.Ok z) ∧ ∀ x ∈ countAnds, x.Ok z :=
  ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩

theorem hintCount_eq (z : ℕ → W) : hintCount z = weight (hB z) := by
  unfold hintCount weight
  rw [Finset.card_filter]
  rw [Finset.sum_range (fun g => ∑ e ∈ Finset.range 16, ((z (mw g)).getLsbD (4 * e + 2)).toNat)]
  simp_rw [Finset.sum_range (fun e => ((z (mw _)).getLsbD (4 * e + 2)).toNat)]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective (fun p : Fin 6 × Fin 256 =>
      ((⟨16 * p.1.val + p.2.val / 16, by omega⟩ : Fin 96), (⟨p.2.val % 16, by omega⟩ : Fin 16))) ?_ _ _ ?_
  · refine (Function.bijective_iff_has_inverse).2 ⟨fun q => (⟨q.1.val / 16, by omega⟩, ⟨16 * (q.1.val % 16) + q.2.val, by omega⟩),
      fun p => ?_, fun q => ?_⟩
    · ext <;> simp <;> omega
    · ext <;> simp <;> omega
  · intro p
    simp only [hB, mN, nib]
    split_ifs with hb <;> simp_all

theorem slot_sound_of (hd : DecodeOk) (hc : CountOk) : SlotSound := by
  intro m hm z h
  obtain ⟨-, -, -, -, hb3⟩ := ands_split m z (check_ands m z h)
  obtain ⟨hdec, hcnt⟩ := b3_split z hb3
  obtain ⟨-, -, hu2, -⟩ := check_units m z h
  obtain ⟨-, -, -, -, hglue⟩ := check_rows m z h
  obtain ⟨c, hc1, hc2⟩ := slot_sib_cap m hm z h
  refine ⟨slot_mu m hm z h, glue_xk z hglue, fun w hw => ?_, ⟨c, hc1, hc2, hd z c hdec hc2⟩, ?_⟩
  · rw [← w1B_eq z hglue w hw]; exact (slot_ct z hu2).symm
  · rw [← hintCount_eq]; exact hc z hcnt

end Aggregate.Circuit.Rounds.Circ.Slot
