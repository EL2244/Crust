import RobustTables.Witness.Run.Met

/-! # The layout of the run for batches of 128 attempts

A batch has `κ` slots if `2f + κ` or more prepare it, and one slot if not. Its attempts fill the slots in order, group by group. -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Witness.Run (Checked)
variable {p : Profile} (X : Firm p) (κ : ℕ) {ε : ℝ}

/-- The number of slots of a batch. -/
def lanes (b : Name) : ℕ := if 2 * p.f + κ ≤ #(X.crew b) then κ else 1
variable {X κ}
theorem lanes_bound (ok : X.Ok ε) (one : 1 ≤ κ) (top : κ ≤ p.f + 1) (b : Name) : 0 < lanes X κ b ∧ lanes X κ b ≤ p.f + 1 ∧ lanes X κ b + 2 * p.f ≤ #(X.crew b) := by
  have := ok.crews b; have := ok.holders.2.1
  unfold lanes; split_ifs <;> omega
variable (κ) in
/-- The data of the run, on the order `e` of the slots. -/
def course (ok : X.Ok ε) (D : Checked X.R) (apart : ∀ s t, s ≠ t → IsUnit (X.R.slot₁ s - X.R.slot₁ t)) (e : Fin (p.f + 1) ≃ X.R.Slot) : X.Course where
  apart := apart
  isSlot s := (ok.rings.slots s).2.1
  twice := D.twice
  Λ := D.Λ
  emb := D.emb
  node := D.node
  most := 128
  deep := 4
  zone b := ({i | i.val < lanes X κ b} : Finset (Fin (p.f + 1))).map e.toEmbedding
  slotOf a := e (.ofNat _ (a % 128 % lanes X κ (a / 128)))
  group a := .ofNat _ (a % 128 / lanes X κ (a / 128))
  width b := (128 + lanes X κ b - 1) / lanes X κ b
  blocks b := if #(X.crew b) < 3 * p.f + 1 then some [8, 8, 8, 6] else none
  A := Fin 128 × Fin (p.f + 1)
  B := Fin 256
  pair x := ((x.1, e.symm x.2.1), x.2.2)
  Dg := Dig
  least := 2 ^ 256
  large := D.residues ▸ (Nat.card_le_card_of_surjective _ IsLocalRing.residue_surjective).trans_eq Nat.card_eq_fintype_card
variable (ok : X.Ok ε) (D : Checked X.R) (apart : ∀ s t, s ≠ t → IsUnit (X.R.slot₁ s - X.R.slot₁ t)) (e : Fin (p.f + 1) ≃ X.R.Slot) (one : 1 ≤ κ) (top : κ ≤ p.f + 1)
include one top
theorem card_zone (b : Name) : #((course κ ok D apart e).zone b) = lanes X κ b := by
  simp only [course, card_map]; rw [Fin.card_filter_val_lt, min_eq_right (lanes_bound ok one top b).2.1]
/-- The layout meets the premises of the run. -/
theorem course_ok [Fintype X.R.Slot] [Fintype X.R.R₁] (all : ∀ b, X.attempts b = List.range' (128 * b) 128) : (course κ ok D apart e).Ok := by
  refine ⟨D.doubles, ⟨D.faithful, D.nodes, D.residues.ge⟩, fun b => ⟨card_zone ok D apart e one top b ▸ (lanes_bound ok one top b).2.2, fun a ha => ?_⟩, fun b => ?_,
    fun x y h => ?_⟩
  · obtain ⟨pos, le, -⟩ := lanes_bound ok one top b
    have at' {a : ℕ} (ha : a ∈ X.attempts b) : a / 128 = b ∧
        ((course κ ok D apart e).group a).val = a % 128 / lanes X κ b ∧ (e.symm ((course κ ok D apart e).slotOf a)).val = a % 128 % lanes X κ b := by
      have h : a / 128 = b := (show ∀ a b : ℕ, 128 * b ≤ a ∧ a < 128 * b + 128 → a / 128 = b by omega) a b (List.mem_range'_1.1 (all b ▸ ha))
      refine ⟨h, ?_, ?_⟩ <;> simp only [course, h, Equiv.symm_apply_apply, Fin.val_ofNat]
      exacts [Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (Nat.mod_lt _ (by norm_num))), Nat.mod_eq_of_lt ((Nat.mod_lt _ pos).trans_le le)]
    obtain ⟨i, g, s⟩ := at' ha
    refine ⟨mem_map.2 ⟨e.symm _, by simpa [s] using Nat.mod_lt _ pos, e.apply_symm_apply _⟩, ?_, fun a' ha' hg hs => ?_⟩
    · rw [g]
      have : a % 128 < 128 := Nat.mod_lt _ (by norm_num)
      exact (Nat.add_div_right _ pos).ge.trans (Nat.div_le_div_right (by omega))
    · obtain ⟨i', g', s'⟩ := at' ha'
      rw [hg, g'] at g; rw [hs, s'] at s
      have : a % 128 = a' % 128 := by rw [← Nat.div_add_mod (a % 128) (lanes X κ b), ← g, ← s, Nat.div_add_mod]
      rw [← Nat.div_add_mod a 128, i, this, ← i', Nat.div_add_mod]
  · by_cases h : #(X.crew b) < 3 * p.f + 1
    · simp only [course, if_pos h]; decide
    · simp only [course, if_neg h]; omega
  · simp only [course, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

end RobustTables.Chain.Witness
