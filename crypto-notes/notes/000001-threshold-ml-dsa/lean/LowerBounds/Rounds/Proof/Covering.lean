import LowerBounds.Rounds.Statement.Covering
import LowerBounds.Rounds.Proof.SameHopLast
/-! Schönheim's bound by double counting, and the counts of Table 3 of proofs/lower-bounds/rounds.md. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset

theorem schonheim_proof : Schonheim := by
  intro α _ t
  induction t with
  | zero =>
    intro U k F _ hcov
    obtain ⟨B, hB, -⟩ := hcov ∅ (by simp)
    simp only [schonheim]
    exact card_pos.2 ⟨B, hB⟩
  | succ t ih =>
    intro U k F hF hcov
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [schonheim]
    have per : ∀ x ∈ U, schonheim (U.card - 1) (k - 1) t ≤ (F.filter (x ∈ ·)).card := by
      intro x hx
      have h1 := ih (U.erase x) (k - 1) ((F.filter (x ∈ ·)).image (·.erase x))
        (fun B' hB' => by
          obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
          obtain ⟨hBF, hxB⟩ := mem_filter.1 hB
          refine ⟨erase_subset_erase x (hF B hBF).1, ?_⟩
          rw [card_erase_of_mem hxB]
          have := (hF B hBF).2
          omega)
        (fun S hS => by
          obtain ⟨hSU, hSc⟩ := mem_powersetCard.1 hS
          have hxS : x ∉ S := fun h => by simpa using hSU h
          obtain ⟨B, hB, hsub⟩ := hcov (insert x S) (mem_powersetCard.2
            ⟨insert_subset hx (hSU.trans (erase_subset x U)), by rw [card_insert_of_notMem hxS, hSc]⟩)
          refine ⟨B.erase x, mem_image.2 ⟨B, mem_filter.2 ⟨hB, hsub (mem_insert_self x S)⟩, rfl⟩, fun y hy => ?_⟩
          exact mem_erase.2 ⟨fun e => hxS (e ▸ hy), hsub (mem_insert_of_mem hy)⟩)
      rw [card_erase_of_mem hx] at h1
      exact h1.trans card_image_le
    have dc : ∑ x ∈ U, (F.filter (x ∈ ·)).card ≤ k * F.card := by
      calc ∑ x ∈ U, (F.filter (x ∈ ·)).card = ∑ B ∈ F, (U.filter (· ∈ B)).card := by
            simp only [card_eq_sum_ones, sum_filter]
            exact sum_comm
        _ ≤ ∑ _B ∈ F, k := sum_le_sum fun B hB =>
            (card_le_card fun y hy => (mem_filter.1 hy).2).trans (hF B hB).2
        _ = k * F.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have key : U.card * schonheim (U.card - 1) (k - 1) t ≤ k * F.card := by
      calc U.card * schonheim (U.card - 1) (k - 1) t = ∑ _x ∈ U, schonheim (U.card - 1) (k - 1) t := by
            rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ U, (F.filter (x ∈ ·)).card := sum_le_sum per
        _ ≤ _ := dc
    simp only [schonheim]
    rw [Nat.div_le_iff_le_mul_add_pred hk]
    omega

theorem every_silent_sharp_proof : EverySilentSharp := by
  intro n Ω Key St Msg M W Y C Z _ N own f j K μ ω R hK hfn hall
  have cover : schonheim n f j ≤ (N.late own f μ ω R ∅).card := by
    have h := schonheim_proof (Fin n) j univ f ((N.late own f μ ω R ∅).image fun w => (own (N.key ω) w)ᶜ)
      (fun B hB => by
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hB
        refine ⟨subset_univ _, ?_⟩
        have := (mem_filter.1 hw).2.1
        rw [card_compl, Fintype.card_fin]
        omega)
      (fun S hS => by
        obtain ⟨a, w, hF, hd, hq⟩ := hall S hS
        exact ⟨_, mem_image.2 ⟨w, N.full_last own f μ ω R hF hd hq, rfl⟩,
          fun y hy => mem_compl.2 fun ho => disjoint_left.1 hd ho hy⟩)
    rw [card_univ, Fintype.card_fin] at h
    exact h.trans card_image_le
  have hl := N.late_le own f μ ω R hK ∅
  rw [card_empty, Nat.sub_zero] at hl
  refine ⟨cover.trans (card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2.2.trans
    (card_le_card fun h hh => mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hh).2).2⟩)⟩), ?_⟩
  calc (n - f - 1) * schonheim n f j ≤ (n - f - 1) * (N.late own f μ ω R ∅).card := Nat.mul_le_mul_left _ cover
    _ = (N.late own f μ ω R ∅).card * (n - f - 1) := mul_comm _ _
    _ ≤ n * K := hl

theorem last_numbers_proof : LastNumbers := by
  have e1 : schonheim 100 33 1 = 4 := by decide +kernel
  have e2 : schonheim 100 33 2 = 13 := by decide +kernel
  have e3 : schonheim 100 33 3 = 40 := by decide +kernel
  have e4 : schonheim 100 33 4 = 125 := by decide +kernel
  have e5 : schonheim 100 33 5 = 394 := by decide +kernel
  have e6 : schonheim 100 33 6 = 1370 := by decide +kernel
  refine ⟨by simp [List.range_succ, e1, e2, e3, e4, e5, e6], fun K i hi h => ?_⟩
  interval_cases i <;> simp_all <;> omega

end LowerBounds.Rounds
