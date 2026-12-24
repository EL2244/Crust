import MoulinTables.Witness.Sharing
import MoulinTables.Proof.Honest.Point
import MoulinTables.Witness.Key

/-! # Two rows of proofs/frazil.md meet the bounds on a profile, and the premises of honest runs can be met -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical

/-- The `T` parties from number `c` on, around the circle of all parties. -/
def turned (n T c : ℕ) : Finset (Fin (n + 1)) := ({j | j.val < T} : Finset (Fin (n + 1))).map (Equiv.addRight (Fin.ofNat (n + 1) c)).toEmbedding
theorem card_turned {n T : ℕ} (h : T ≤ n + 1) (c : ℕ) : #(turned n T c) = T := by
  rw [turned, card_map, Fin.card_filter_val_lt, min_eq_right h]
/-- All `n + 1` holders prepare, panels turn with the attempt and the place, the widths are the least ones and the ranking is Moulin's. -/
def row (n f T T₁ T₂ : ℕ) : Profile where
  N := n + 1
  f := f
  T := T
  T₁ := T₁
  T₂ := T₂
  seeds := (n + 1).choose f - 1
  preparers := univ
  wide a i := turned n T₁ (a + i)
  narrow a i := turned n T₂ (a + i)
  dev := (√((Row.three.smooth₁ + 32 * 1183 ^ 2) / (T₁ - f : ℕ)), √((Row.three.smooth₂ + 1200 ^ 2) / (T₂ - f : ℕ)))
  rank := Moulin.ranked
theorem row_ok {n f T T₁ T₂ : ℕ} (a : n + 1 + f < 2 * T) (b : n + 1 ≤ 256) (c : (n + 1).choose f - 1 + 1 ≤ 5200300) (d₁ : f + 1 ≤ T₁) (d₂ : f + 1 ≤ T₂)
    (e₁ : T₁ ≤ n + 1) (e₂ : T₂ ≤ n + 1) : (row n f T T₁ T₂).Ok := by
  have s1 : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s2 : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  have w {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) : x ≤ m * √(x / m) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  exact ⟨by simpa [row] using a, ⟨b, c, d₁, d₂⟩, fun _ => ⟨fun _ => card_turned e₁ _, fun _ => card_turned e₂ _⟩,
    ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, w (by positivity) (Nat.sub_pos_of_lt d₁), w (by positivity) (Nat.sub_pos_of_lt d₂)⟩,
    Honest.ranked_injective⟩
/-- 17 of 25 beside 8, with panels of 12 and 17. -/
def large : Profile := row 24 8 17 12 17
/-- 3 of 4 beside 1, with panels of 2 and 3. -/
def small : Profile := row 3 1 3 2 3
/-- **Both rows are in bounds.** -/
theorem rows_ok : large.Ok ∧ small.Ok ∧ large.seeds + 1 = 1081575 ∧ small.seeds + 1 = 4 :=
  ⟨row_ok (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    row_ok (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by decide +kernel, by decide +kernel⟩

attribute [local irreducible] Ball in
/-- **The premises of honest runs are met on both rows,** for each corrupt set, each two signer sets, each stock of 1 to 16 attempts and each matrix, by
points of a true sharing, a key with entries up to 4 in both parts and a constant hash whose challenge is admitted and has 49 nonzero coefficients. -/
theorem runs_met : ∀ p ∈ [large, small], p.rank = Moulin.ranked ∧ p.T₂ ≤ 25 ∧ (∃ S : Finset p.Party, #S = p.T) ∧
    ∀ (C C' S S' : Finset p.Party) (k r : ℕ) (A : Rho × Mat), C ⊆ C' → #C' ≤ p.f → #S = p.T → #S' = p.T → 1 ≤ k → k ≤ 16 →
      ∃ (v : Choices p) (s : Pair) (o : Out), v.stock = k ∧ v.digits = r ∧ v.signers = S ∧ v.signers' = S' ∧ Runs C k v (A, s) ∧ size s.1 = 4 ∧
        size s.2 = 4 ∧ sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o) ∧ ∃ h₁ h₂, ∀ a, v.points a = shared h₁ h₂ C' 0 0 a := by
  intro p hp
  have ⟨ok, u, rk, hN, hT, hT₂⟩ : p.Ok ∧ p.preparers = univ ∧ p.rank = Moulin.ranked ∧ p.N ≤ 31 ∧ p.T ≤ p.N ∧ p.T₂ ≤ 25 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨rows_ok.1, rfl, by rw [large, row], by decide, by decide, by decide⟩,
      ⟨rows_ok.2.1, rfl, by rw [small, row], by decide, by decide, by decide⟩]
  refine ⟨rk, hT₂, (exists_subset_card_eq (s := univ) (by simpa using hT)).imp fun _ h => h.2, fun C C' S S' k r A hC hf hS hS' k1 k2 => ?_⟩
  obtain ⟨h₁⟩ := held_exists hN 16
  obtain ⟨h₂⟩ := held_exists hN 15
  obtain ⟨o, b₁, b₂⟩ : ∃ o, sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o) := ⟨answer, answer_admitted⟩
  have := ok.sizes.2.2.2
  exact ⟨⟨k, r, S, S', [k], [], 0, 0, shared h₁ h₂ C' 0 0, 0, fun _ => List.replicate (p.T₂ - 1) 0⟩, someKey, o, rfl, rfl, rfl, rfl,
    ⟨ok, (card_le_card hC).trans hf, by simp [u, hS, hS'], k1, k2, le_rfl, by simp,
      fun a => ⟨(true_sharing h₁ h₂ C' 0 0 a ok hC hf).1, by simp; omega⟩, key_passes.2.2⟩,
    key_passes.1, key_passes.2.1, b₁, b₂, h₁, h₂, fun _ => rfl⟩

end MoulinTables.Witness
