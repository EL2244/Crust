import MoulinTables.Witness.Rows
import MoulinTables.Statement.Two.Honest

/-! # Two rows of proofs/frazil.md in two rounds meet the bounds on a profile, and the premises of honest runs can be met -/
noncomputable section
namespace MoulinTables.Two.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinTables.Witness (Held held_exists turned card_turned someKey key_passes answer answer_admitted)

/-- All `n + 1` holders prepare, panels turn with the attempt and the place, the widths are the least ones and the ranking is Moulin's. -/
def row (r : Row) (p' n f T T₁ T₂ : ℕ) : Profile where
  N := n + 1
  f := f
  T := T
  T₁ := T₁
  T₂ := T₂
  seeds := (n + 1).choose f - 1
  preparers := univ
  wide a i := turned n T₁ (a + i)
  narrow a i := turned n T₂ (a + i)
  dev := (√((r.smooth₁ + 32 * 1183 ^ 2) / (T₁ - f : ℕ)), √((r.smooth₂ + 1200 ^ 2) / (T₂ - f : ℕ)))
  rank := Moulin.ranked
  row := r
  digit := p'
theorem row_ok {r : Row} {p' n f T T₁ T₂ : ℕ} (a : n + 1 + f < 2 * T) (b : n + 1 ≤ 256) (c : Fits r ((n + 1).choose f - 1) p') (d₁ : f + 1 ≤ T₁)
    (d₂ : f + 1 ≤ T₂) (e₁ : T₁ ≤ n + 1) (e₂ : T₂ ≤ n + 1) : (row r p' n f T T₁ T₂).Ok := by
  have s1 : 0 ≤ r.smooth₁ := by unfold Row.smooth₁; cases r <;> positivity
  have s2 : 0 ≤ r.smooth₂ := by unfold Row.smooth₂; cases r <;> positivity
  have w {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) : x ≤ m * √(x / m) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  exact ⟨by simpa [row] using a, ⟨b, c, d₁, d₂⟩, fun _ => ⟨fun _ => card_turned e₁ _, fun _ => card_turned e₂ _⟩,
    ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, w (by positivity) (Nat.sub_pos_of_lt d₁), w (by positivity) (Nat.sub_pos_of_lt d₂)⟩,
    Honest.ranked_injective⟩
/-- 17 of 25 beside 8, on row 2 with `p' = 101` and panels of 12 and 17. -/
def large : Profile := row .two 101 24 8 17 12 17
/-- 7 of 10 beside 3, on row 2s with `p' = 151` and panels of 5 and 7. -/
def middle : Profile := row .twoSmall 151 9 3 7 5 7
/-- **Both rows are in bounds.** -/
theorem rows_ok : large.Ok ∧ middle.Ok ∧ large.seeds + 1 = 1081575 ∧ middle.seeds + 1 = 120 :=
  ⟨row_ok (by norm_num) (by norm_num) ⟨nofun, by decide +kernel, by norm_num, nofun⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    row_ok (by norm_num) (by norm_num) ⟨nofun, by decide +kernel, by norm_num, fun _ => ⟨by decide +kernel, by norm_num⟩⟩ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), by decide +kernel, by decide +kernel⟩

section Sharing
variable {p : Profile} (h₁ : Held p.Party (Ring p.row)) (h₂ : Held p.Party (ZMod (2 ^ (p.row.n - 1)))) (C' : Finset p.Party)
  (y₁ : Fin (5 * 256) → p.Party → h₁.R) (y₂ : Fin (6 * 256) → p.Party → h₂.R) (a : Name)
/-- The split of a sharing through the points `y₁` and `y₂` of `C⁺`, with no move. -/
def shared : Split p where
  unit₁ j i := h₁.unit (p.wide a i) C' j
  base₁ j i := h₁.share (p.wide a i) C' p.row.k₁ (y₁ i) 0 j
  unit₂ j i := h₂.unit (p.narrow a i) C' j
  base₂ j i := h₂.share (p.narrow a i) C' p.row.k₂ (y₂ i) 0 j
  move₁ := 0
  move₂ := 0
/-- **A true sharing meets the premise on points.** Its units sum to 1 over the honest members of each panel and vanish on `C⁺`, the value that the noise
of a member reads is its weighted point, and the bases of a panel sum to 0. -/
theorem true_sharing (ok : p.Ok) {C : Finset p.Party} (hC : C ⊆ C') (hf : #C' ≤ p.f) : let s := shared h₁ h₂ C' y₁ y₂ a
    s.Sums C a ∧ (∀ j ∈ C', s.unit₁ j = 0 ∧ s.unit₂ j = 0) ∧
    (∀ (x : Pair) j, (∀ i, s.unit₁ j i * p.row.k₁ * x.1 i + s.base₁ j i = h₁.share (p.wide a i) C' p.row.k₁ (y₁ i) (x.1 i) j) ∧
      ∀ i, s.unit₂ j i * p.row.k₂ * x.2 i + s.base₂ j i = h₂.share (p.narrow a i) C' p.row.k₂ (y₂ i) (x.2 i) j) ∧
    (∀ i, ∑ j ∈ p.wide a i, s.base₁ j i = 0) ∧ ∀ i, ∑ j ∈ p.narrow a i, s.base₂ j i = 0 := by
  have w (i) : #C' < #(p.wide a i) := by have := (ok.panels a).1 i; have := ok.sizes.2.2.1; omega
  have n (i) : #C' < #(p.narrow a i) := by have := (ok.panels a).2 i; have := ok.sizes.2.2.2; omega
  exact ⟨⟨fun i => h₁.sum_unit _ _ (w i) hC, fun i => h₂.sum_unit _ _ (n i) hC⟩,
    fun j hj => ⟨funext fun _ => h₁.unit_mem _ _ hj, funext fun _ => h₂.unit_mem _ _ hj⟩,
    fun x j => ⟨fun i => (h₁.share_eq ..).symm, fun i => (h₂.share_eq ..).symm⟩,
    fun i => (h₁.sum_share _ _ _ _ (w i) 0).trans (mul_zero _), fun i => (h₂.sum_share _ _ _ _ (n i) 0).trans (mul_zero _)⟩
end Sharing

theorem held_at {N n : ℕ} (hN : N ≤ 31) (hn : n ≠ 0) : Nonempty (Held (Fin N) (ZMod (2 ^ n))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact held_exists hN n
attribute [local irreducible] Ball in
/-- **The premises of honest runs are met on both rows,** for each corrupt set, each two signer sets, each stock of 1 to 16 attempts and each matrix, by
points of a true sharing, a key with entries up to 4 in both parts and a constant hash whose challenge is admitted and has 49 nonzero coefficients. -/
theorem runs_met : ∀ p ∈ [large, middle], p.rank = Moulin.ranked ∧ p.T₂ ≤ 25 ∧ (∃ S : Finset p.Party, #S = p.T) ∧
    ∀ (C C' S S' : Finset p.Party) (k r : ℕ) (A : Rho × Mat), C ⊆ C' → #C' ≤ p.f → #S = p.T → #S' = p.T → 1 ≤ k → k ≤ 16 →
      ∃ (v : Choices p) (s : Pair) (o : Out), v.stock = k ∧ v.digits = r ∧ v.signers = S ∧ v.signers' = S' ∧ Runs C k v (A, s) ∧ size s.1 = 4 ∧
        size s.2 = 4 ∧ sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o) ∧ ∃ h₁ h₂, ∀ a, v.points a = shared h₁ h₂ C' 0 0 a := by
  intro p hp
  have ⟨ok, u, rk, hN, hT, hT₂⟩ : p.Ok ∧ p.preparers = univ ∧ p.rank = Moulin.ranked ∧ p.N ≤ 31 ∧ p.T ≤ p.N ∧ p.T₂ ≤ 25 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨rows_ok.1, rfl, by rw [large, row], by decide, by decide, by decide⟩,
      ⟨rows_ok.2.1, rfl, by rw [middle, row], by decide, by decide, by decide⟩]
  refine ⟨rk, hT₂, (exists_subset_card_eq (s := univ) (by simpa using hT)).imp fun _ h => h.2, fun C C' S S' k r A hC hf hS hS' k1 k2 => ?_⟩
  obtain ⟨h₁⟩ := held_at (n := p.row.n) hN (by cases p.row <;> decide)
  obtain ⟨h₂⟩ := held_at (n := p.row.n - 1) hN (by cases p.row <;> decide)
  obtain ⟨o, b₁, b₂⟩ : ∃ o, sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o) := ⟨answer, answer_admitted⟩
  have := ok.sizes.2.2.2
  exact ⟨⟨k, r, S, S', [k], 0, shared h₁ h₂ C' 0 0, 0, fun _ => List.replicate (p.T₂ - 1) 0⟩, someKey, o, rfl, rfl, rfl, rfl,
    ⟨ok, (card_le_card hC).trans hf, by simp [u, hS, hS'], k1, k2, le_rfl, by simp,
      fun a => ⟨(true_sharing h₁ h₂ C' 0 0 a ok hC hf).1, by simp; omega⟩, key_passes.2.2⟩,
    key_passes.1, key_passes.2.1, b₁, b₂, h₁, h₂, fun _ => rfl⟩

end MoulinTables.Two.Witness
