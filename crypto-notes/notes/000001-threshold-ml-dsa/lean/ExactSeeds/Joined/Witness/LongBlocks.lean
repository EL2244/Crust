import ExactSeeds.Joined.Witness.LongBits
import ExactSeeds.Joined.Statement.LongForm
import SeedEngine.Keyed.Witness.Reads
/-! # Values from tables of blocks -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Blocks
open Classical Finset Function Common

/-- The stream for values in `α`: an element of `β` for a seed, and else a string with 300 bits more than the values take. -/
@[reducible] def Raw (β α : Type) [Fintype α] : Bool → Type | true => β | false => Fin (2 ^ (Nat.clog 2 (Fintype.card α) + 300))
instance {β α : Type} [Fintype β] [Fintype α] : (s : Bool) → Fintype (Raw β α s) | true | false => inferInstance
instance {β α : Type} [Nonempty β] [Fintype α] : (s : Bool) → Nonempty (Raw β α s) | true | false => inferInstance
/-- A stream as a number modulo the count of values. -/
def read {α β : Type} [Fintype α] [Nonempty α] [Fintype β] (r : β) : α :=
  (Fintype.equivFin _).symm ⟨(Fintype.equivFin β r).val % Fintype.card α, Nat.mod_lt _ Fintype.card_pos⟩
theorem near_of_card {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (h : Fintype.card α * 2 ^ 300 ≤ Fintype.card β) :
    statDist ((unif β).map read) (unif α) ≤ 1 / 2 ^ 300 := by
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  have : NeZero (Fintype.card β) := ⟨Fintype.card_ne_zero⟩
  have pos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have m := SeedEngine.Keyed.Witness.mod_near (Fintype.card β) (Fintype.card α)
  rw [← unif_map_equiv (Fintype.equivFin α).symm]
  rw [← unif_map_equiv (Fintype.equivFin β)] at m
  refine le_trans (le_of_eq_of_le ?_ (statDist_map _ _ (Fintype.equivFin α).symm)) (m.trans ?_)
  · rw [PMF.map_comp, PMF.map_comp]; rfl
  · rw [div_le_div_iff₀ pos (by positivity), one_mul]
    exact_mod_cast h
variable {Blk κ : Type} [Fintype Blk] [Nonempty Blk]
theorem read_near {α : Type} [Fintype α] [Nonempty α] {seed : Bool} {c b : ℕ} (card : Fintype.card Blk = 2 ^ 128)
    (h : seed → ∃ a, Under α a ∧ a + 300 ≤ 128 * (c * b)) :
    statDist ((unif (Raw (Fin c → Fin b → Blk) α seed)).map read) (unif α) ≤ 1 / 2 ^ 300 := by
  refine near_of_card ?_
  cases seed
  · exact (Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two _)).trans_eq ((pow_add ..).symm.trans (Fintype.card_fin _).symm)
  · obtain ⟨a, k, le⟩ := h rfl
    have e : Fintype.card (Fin c → Fin b → Blk) = 2 ^ (128 * (c * b)) := by
      simp only [Fintype.card_fun, Fintype.card_fin, card, ← pow_mul, mul_comm b c, mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.card_eq_fintype_card (α := α) ▸ k.le)).trans
      (((pow_add ..).symm.trans_le (Nat.pow_le_pow_right two_pos le)).trans_eq e.symm)
/-- The label of the engine is that of a seed. -/
def seeded {E : SeedEngine.Setting} [E.Chosen] : E.Use → Bool | .seed .. => true | _ => false

variable [Fintype κ] [Nonempty κ] {α : Type} [Fintype α] [Nonempty α] {z : Cut} (enc : κ → Equiv.Perm Blk) (ctr₁ : Fin z.b₁ ↪ Blk)
  (ctr₂ : Fin z.b₂ ↪ Blk) {r : Role}
theorem first_batch (e : r = .batch) : (unif (r.Key κ α)).map (r.first enc ctr₁) =
    (unif κ).map fun k => Equiv.cast (show (Fin z.b₁ → Blk) = r.Half z Blk κ α by rw [e]) fun i => enc k (ctr₁ i) := by
  subst e; rfl
theorem second_run (e : r = .run) : (unif (r.Half z Blk κ α)).map (r.second enc ctr₂) =
    (unif κ).map fun k => Equiv.cast (show (Fin z.b₂ → Blk) = r.Row z Blk α by rw [e]) fun i => enc k (ctr₂ i) := by
  subst e; rfl
omit [Nonempty Blk] in
/-- Half of more than `2 · 2^(128 n)` values do not fit into `n` blocks. -/
theorem lt_of_share (card : Fintype.card Blk = 2 ^ 128) {δ : ℝ} (half : δ ≤ 1 / 2) {N m n : ℕ}
    (a : (1 - δ) * N ≤ (Fintype.card Blk : ℝ) ^ m) (b : 2 * 2 ^ (128 * n) < N) : n < m := by
  by_contra le
  have c : Fintype.card Blk ^ m ≤ 2 ^ (128 * n) := by
    rw [card, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ (128 * n) = K at b c
  have b' : (2 : ℝ) * K < N := by exact_mod_cast b
  have c' : (Fintype.card Blk : ℝ) ^ m ≤ K := by exact_mod_cast c
  nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
end ExactSeeds.Joined.Witness.Blocks
