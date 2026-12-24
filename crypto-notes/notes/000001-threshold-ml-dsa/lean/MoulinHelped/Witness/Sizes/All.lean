import MoulinHelped.Proof.Forms
import MoulinHelped.Witness.Sizes.Spec
noncomputable section
namespace MoulinHelped.Witness.Sizes
set_option exponentiation.threshold 600
open Common Finset MoulinMajority

abbrev setup (T f : ℕ) : Setup := ⟨25, 2 ^ 64, 1, 2 ^ 59, 2 ^ 15, 2 ^ 64, {j | j.val < f}, fun _ => 0, fun j => j.val + 1, fun _ => T, fun _ => .c32, fun _ => f⟩
abbrev batch (T f k w : ℕ) : Task (setup T f) := .batch univ ⟨0, 0, 0, default, 0⟩ ⟨32, k, w, Icc 1 T⟩
theorem on (T f ρ : ℕ) : (setup T f).members ρ = if ρ = 0 then univ else ∅ := by
  ext j; by_cases h : ρ = 0 <;> simp [Setup.members, h, eq_comm]
theorem ok {T f : ℕ} (c : #(setup T f).corrupt ≤ f) (h : 1 ≤ f ∧ f < T) (h' : max T (2 * f + 1) ≤ 25) : (setup T f).Ok := by
  refine ⟨fun j => ⟨by simp, by have := j.2; simp at this ⊢; omega⟩, fun ρ => ⟨fun a _ b _ h => by simpa using h, (card_le_card inter_subset_right).trans c, ?_⟩⟩
  rw [on]; by_cases e : ρ = 0
  · right; exact ⟨h, by simpa [e, Setup.minBatch] using h', rfl⟩
  · left; simp [e]
theorem enough {T f k w : ℕ} (h' : max T (2 * f + 1) ≤ 25) : (batch T f k w).parties ⊆ (setup T f).members (batch T f k w).committee ∧
    (batch T f k w).parties.Nonempty ∧ (batch T f k w).Enough := by
  refine ⟨by simp [Task.parties, Task.committee, on], by simp [Task.parties], by simpa [Setup.minBatch] using h', by simp, fun x hx => ?_⟩
  have := mem_Icc.1 hx
  exact mem_image.2 ⟨⟨x - 1, by show x - 1 < 25; omega⟩, mem_univ _, by show x - 1 + 1 = x; omega⟩
theorem plain {T f : ℕ} (c : #(setup T f).corrupt ≤ f) (h : 1 ≤ f ∧ f < T) (h' : max T (2 * f + 1) ≤ 25) (s : #(batch T f 0 0).signers = T)
    (s' : #((batch T f 0 0).signers ∩ (setup T f).corrupt) = f) : Sized T f 0 25 :=
  ⟨setup T f, batch T f 0 0, ok c h h', by simp [Clean.Sizes], rfl, on .., rfl, rfl, rfl, rfl, by norm_num, by norm_num, rfl,
    ⟨(enough h').1, (enough h').2.1, (enough h').2.2, by simp⟩, rfl, rfl, rfl, by simp [Task.holders, Task.parties], s, s'⟩
theorem holders : #(batch 9 8 5 17).holders = 17 := by
  have s : #(batch 9 8 5 17).signers = 9 := by decide
  have n := (sort_nodup (univ \ (batch 9 8 5 17).signers) (· ≤ ·)).sublist (List.take_sublist (17 - #(batch 9 8 5 17).signers) _)
  simp only [Task.holders]
  rw [card_union_of_disjoint (disjoint_left.2 fun a h h' => (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h')))).2 h),
    List.toFinset_card_of_nodup n, List.length_take, length_sort, card_univ_sdiff, s]
  rfl
theorem packed : Sized 9 8 5 17 :=
  ⟨setup 9 8, batch 9 8 5 17, ok (by decide) (by omega) (by omega), by simp [Clean.Sizes], rfl, on .., rfl, rfl, rfl, rfl, by norm_num, by norm_num, rfl,
    ⟨(enough (by omega)).1, (enough (by omega)).2.1, (enough (by omega)).2.2, by simp [Task.f, Setup.minBatch]⟩, rfl, rfl, rfl,
    holders, by decide, by decide⟩
theorem oneBit : OneBit := fun G A n M h one => by
  intro x hx
  have b := Forms.oneKey G A n M h one
  have c : 0 ≤ collision n M := by unfold collision; positivity
  have r : (0 : ℝ) ≤ G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 := by positivity
  have lo : (1 : ℝ) / 2 ^ 132 ≤ x := by unfold floor at hx; norm_num at hx r ⊢; linarith
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) lo
  have p : x ^ (511 / 512 : ℝ) ≤ 1.3 * x := by
    have e : x ^ (511 / 512 : ℝ) = x * x ^ (-(1 / 512) : ℝ) := by
      rw [← Real.rpow_one_add' x0.le (by norm_num)]; norm_num
    have m : x ^ (-(1 / 512) : ℝ) ≤ (1 / 2 ^ 132 : ℝ) ^ (-(1 / 512) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) lo (by norm_num)
    have k : (1 / 2 ^ 132 : ℝ) ^ (-(1 / 512) : ℝ) ≤ 1.3 := by
      refine le_of_pow_le_pow_left₀ (n := 512) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [e, mul_comm]; exact mul_le_mul_of_nonneg_right (m.trans k) x0.le
  unfold floor at hx
  change forgery G A ≤ 1.07 * x ^ (511 / 512 : ℝ) + _ + _ + _ + _ at b
  linarith
theorem floor_le : Floor := fun G n M r hn hM => by
  have r : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast r
  have hn : (n : ℝ) ≤ 2 ^ 200 := by exact_mod_cast hn
  have hM : (M : ℝ) ≤ 2 ^ 90 := by exact_mod_cast hM
  unfold floor collision fixedPoint
  constructor
  · calc _ ≤ (2 : ℝ) ^ 64 / 2 ^ 329 + 2 ^ 64 / 2 ^ 169 + 1 / 2 ^ 133 + (2 ^ 200 + 1024 * (2 ^ 90 + 2)) ^ 2 / 2 ^ 513 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ ((2 : ℝ) ^ 200 + 4096 * (2 ^ 90 + 2)) / 2 ^ 512 := by gcongr
      _ ≤ _ := by norm_num
theorem all : All := ⟨⟨plain (by decide) (by omega) (by omega) (by decide) (by decide), plain (by decide) (by omega) (by omega) (by decide) (by decide), packed⟩,
  oneBit, floor_le⟩
end MoulinHelped.Witness.Sizes
