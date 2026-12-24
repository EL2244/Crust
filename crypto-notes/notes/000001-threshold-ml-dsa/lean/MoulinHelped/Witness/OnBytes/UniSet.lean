import MoulinHelped.Witness.OnBytes.UniHost
import MoulinHelped.Witness.OnBytes.UniOk
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Witness
variable {m r : ℕ}

theorem corrupt_card (ρ : ℕ) : #((uniSetup m r).members ρ ∩ (uniSetup m r).corrupt) ≤ (uniSetup m r).f ρ := by
  by_cases hρ : ρ % 3 = 0 ∧ m ≤ ρ / 3 ∧ ρ / 3 < m + shapes m r
  · have hfit := shape_block hρ.2.1 hρ.2.2
    have ht : (uniSetup m r).threshold ρ = (shapeOf m r (ρ / 3)).t := if_pos ⟨hρ.1, hρ.2.1⟩
    have hf : (uniSetup m r).f ρ = (shapeOf m r (ρ / 3)).f := if_pos ⟨hρ.1, hρ.2.1⟩
    rw [hf]
    calc #((uniSetup m r).members ρ ∩ (uniSetup m r).corrupt)
        ≤ #{i ∈ range (shapeOf m r (ρ / 3)).places.length | (shapeOf m r (ρ / 3)).places[i]? = some none} := by
          apply card_le_card_of_injOn (fun j => j.val % 256)
          · intro j hj
            rw [mem_coe, mem_inter] at hj
            obtain ⟨h1, -⟩ := mem_on.1 hj.1
            obtain ⟨-, h2, -, h4⟩ := corrupt_part hj.2
            rw [h1] at h2 h4
            rw [mem_coe, mem_filter, mem_range]
            exact ⟨h2, h4⟩
          · intro a ha b hb hab
            rw [mem_coe, mem_inter] at ha hb
            have a1 := (mem_on.1 ha.1).1
            have b1 := (mem_on.1 hb.1).1
            have : a.val % 256 = b.val % 256 := hab
            exact Fin.ext (by omega)
      _ = (shapeOf m r (ρ / 3)).places.count none := by convert count_idx none (shapeOf m r (ρ / 3)).places
      _ ≤ (shapeOf m r (ρ / 3)).f := hfit.2.2.2.2.2
  · have : (uniSetup m r).members ρ ∩ (uniSetup m r).corrupt = ∅ := by
      ext j
      constructor
      · intro hj
        rw [mem_inter] at hj
        obtain ⟨h1, h2⟩ := mem_on.1 hj.1
        obtain ⟨h3, -, h5, -⟩ := corrupt_part hj.2
        have := block_lt j
        exact absurd ⟨by omega, by omega, by omega⟩ hρ
      · intro hj; simp at hj
    rw [this]; exact Nat.zero_le _

theorem uni_ok : (uniSetup m r).Ok := by
  refine ⟨fun j => ⟨(point_le j).1, point_le_128 j⟩, fun ρ => ⟨mono_on ρ, corrupt_card ρ, ?_⟩⟩
  by_cases hb : ρ / 3 < m + shapes m r
  · right
    rw [card_on ρ hb]
    by_cases hs : ρ % 3 = 0 ∧ m ≤ ρ / 3
    · have hfit := shape_block hs.2 hb
      have hl : len m r (ρ / 3) (ρ % 3) = (shapeOf m r (ρ / 3)).places.length := by
        unfold len size; rw [if_pos hs.1, if_neg (by omega)]
      have ht : (uniSetup m r).threshold ρ = (shapeOf m r (ρ / 3)).t := if_pos hs
      have hc : (uniSetup m r).params ρ = (shapeOf m r (ρ / 3)).cls := if_pos hs
      have hf : (uniSetup m r).f ρ = (shapeOf m r (ρ / 3)).f := if_pos hs
      rw [hl, hc]
      refine ⟨⟨by rw [hf]; exact hfit.1.1, by rw [hf, ht]; exact hfit.1.2.1⟩, ?_, hfit.2.2.2.1⟩
      show max ((uniSetup m r).threshold ρ) (2 * (uniSetup m r).f ρ + 1) ≤ _
      rw [ht, hf]; exact max_le hfit.2.1 hfit.1.2.2
    · have ht : (uniSetup m r).threshold ρ = 3 := if_neg hs
      have hc : (uniSetup m r).params ρ = .c32 := if_neg hs
      have hf : (uniSetup m r).f ρ = 1 := if_neg hs
      rw [hc]
      refine ⟨⟨by rw [hf], by rw [hf, ht]; norm_num⟩, ?_, rfl⟩
      show max ((uniSetup m r).threshold ρ) (2 * (uniSetup m r).f ρ + 1) ≤ _
      have h3 := (len_bounds (m := m) (r := r) (ρ / 3) (ρ % 3)).1
      rw [ht, hf]; exact max_le h3 (by omega)
  · left; exact on_empty ρ hb

theorem uni_kit_ok : (uniKit m r).Ok := by
  refine ⟨uni_ok, fun j => (point_le j).2, uni_host_idem, fun y c => ?_⟩
  show (List.ofFn c ++ List.replicate 1536 0).length = 1568
  simp only [List.length_append, List.length_ofFn, List.length_replicate]
end MoulinHelped.ByteMove.Wit
