import SeedEngine.Setup.Statement.Honest
/-! The families of the designs, and the figures. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal
namespace Net

theorem ranked_eq {N : ℕ} (j₀ : Fin N) {B : Finset (Fin N)} (h : 0 < #B) (i : ℕ) :
    ranked j₀ B i = (B.sort (· ≤ ·))[i % #B]'(by simpa using Nat.mod_lt i h) := by
  unfold ranked; rw [List.getD_eq_getElem]
theorem ranked_mem {N : ℕ} (j₀ : Fin N) {B : Finset (Fin N)} (h : 0 < #B) (i : ℕ) : ranked j₀ B i ∈ B := by
  rw [ranked_eq j₀ h, ← mem_sort (r := (· ≤ ·))]; exact List.getElem_mem _
theorem ranked_ne {N : ℕ} (j₀ : Fin N) {B : Finset (Fin N)} (h : 2 ≤ #B) (i : ℕ) : ranked j₀ B i ≠ ranked j₀ B (i + 1) := by
  rw [ranked_eq j₀ (by omega), ranked_eq j₀ (by omega)]
  intro e
  have k := (List.Nodup.getElem_inj_iff (sort_nodup B (· ≤ ·))).1 e
  have := (Nat.modEq_iff_dvd' (Nat.le_succ i)).1 k
  rw [Nat.succ_sub (le_refl i), Nat.sub_self] at this
  have := Nat.le_of_dvd one_pos this
  omega

end Net
open Net

theorem families : Families := fun N f j₀ holders anchors big ha => by
  refine ⟨fun U σ => ?_, fun U C hC j hj c => ?_⟩
  · have key : family f holders anchors U ⊆ holders ∧ ((family f holders anchors U).Nonempty → 2 ≤ #(family f holders anchors U)) := by
      rcases U with U | B <;> simp only [family] <;> split_ifs with c
      · refine ⟨sdiff_subset, fun _ => ?_⟩
        rw [card_sdiff_of_subset c.1]; omega
      · simp
      · obtain ⟨A, hA, j, hj, rfl⟩ := c
        obtain ⟨j1, j2⟩ := mem_sdiff.1 hj
        refine ⟨insert_subset j1 (ha A hA).1, fun _ => ?_⟩
        have := (ha A hA).2.card_pos
        rw [card_insert_of_notMem j2]; omega
      · simp
    exact ⟨key.1, fun n => ⟨ranked_mem _ n.card_pos _, ranked_mem _ n.card_pos _, ranked_ne _ (key.2 n) _⟩⟩
  · simp only [family] at hj
    split_ifs at hj
    · obtain ⟨a, b⟩ := mem_sdiff.1 hj
      exact b (hC (mem_inter.2 ⟨c, a⟩))
    · simp at hj

set_option exponentiation.threshold 512 in
theorem figures : Figures := fun n N q hn hN hq => by
  have a : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have b : ((n * N : ℕ) : ℝ) ≤ 2 ^ 64 * 32 := by exact_mod_cast Nat.mul_le_mul hn hN
  have c : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  refine ⟨?_, ?_, ?_⟩
  · calc (n : ℝ) ^ 2 / 2 ^ 512 + n / 2 ^ 256 ≤ (2 ^ 64) ^ 2 / 2 ^ 512 + 2 ^ 64 / 2 ^ 256 := by gcongr
      _ < 1 / 2 ^ 191 := by norm_num
  · calc 2 * ((q : ℝ) + (n * N : ℕ)) / 2 ^ 256 ≤ 2 * (2 ^ 128 + 2 ^ 64 * 32) / 2 ^ 256 := by gcongr
      _ < 1 / 2 ^ 126 := by norm_num
  · calc ((n * N : ℕ) : ℝ) * (1 / 2 ^ 174) ≤ 2 ^ 64 * 32 * (1 / 2 ^ 174) := by gcongr
      _ = 1 / 2 ^ 105 := by norm_num

set_option exponentiation.threshold 512 in
theorem atSize : AtSize := fun G W A q hK hD hn hN hf hq => by
  obtain ⟨a, b, -⟩ := figures _ _ q hn hN hq
  have s : (Fintype.card G.Slot : ℝ) ≤ Fintype.card G.Id * 32 := by
    rw [Fintype.card_prod]
    exact_mod_cast Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans hN)
  have f : 0 ≤ W.κ.failure := ENNReal.toReal_nonneg
  have c : (Fintype.card G.Slot : ℝ) * W.κ.failure ≤ Fintype.card G.Id / 2 ^ 169 :=
    calc _ ≤ (Fintype.card G.Id * 32 : ℝ) * (1 / 2 ^ 174) := by gcongr
      _ = _ := by ring
  have d : (1 : ℝ) / 2 ^ 191 + 1 / 2 ^ 126 ≤ 1 / 2 ^ 125 := by norm_num
  simp only [wiredBound, wiredTerms, bound, hK, hD]
  push_cast at a b ⊢
  linarith

end SeedEngine.Setup.Proof
