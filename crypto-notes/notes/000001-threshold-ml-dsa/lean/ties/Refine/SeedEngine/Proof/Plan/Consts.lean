import Refine.SeedEngine.Proof.Plan.Calls
/-! # Constants, and clones that are copies -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)

theorem shl_one (k : I32) (n : ℕ) (e : k.val = n) (h : n < 64) : (1#u64 <<< k : Result U64) ⦃ r => r.val = 2 ^ n ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, e, Int.toNat_natCast, Nat.one_shiftLeft, U64.size, U64.numBits]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)
@[step] theorem rule_open_rows : rule.OPEN_ROWS ⦃ r => r.val = 2 ^ 1 ⦄ := by unfold rule.OPEN_ROWS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_claims : rule.CLAIMS ⦃ r => r.val = 2 ^ 2 ⦄ := by unfold rule.CLAIMS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_link_sums : rule.LINK_SUMS ⦃ r => r.val = 2 ^ 3 ⦄ := by unfold rule.LINK_SUMS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_tree_products : rule.TREE_PRODUCTS ⦃ r => r.val = 2 ^ 4 ⦄ := by unfold rule.TREE_PRODUCTS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_tree_last : rule.TREE_LAST ⦃ r => r.val = 2 ^ 5 ⦄ := by unfold rule.TREE_LAST; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_tree_coins : rule.TREE_COINS ⦃ r => r.val = 2 ^ 6 ⦄ := by unfold rule.TREE_COINS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_tie_weights : rule.TIE_WEIGHTS ⦃ r => r.val = 2 ^ 7 ⦄ := by unfold rule.TIE_WEIGHTS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_coin_rows : rule.COIN_ROWS ⦃ r => r.val = 2 ^ 8 ⦄ := by unfold rule.COIN_ROWS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_weights : rule.WEIGHTS ⦃ r => r.val = 2 ^ 9 ⦄ := by unfold rule.WEIGHTS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_level_coins : rule.LEVEL_COINS ⦃ r => r.val = 2 ^ 10 ⦄ := by unfold rule.LEVEL_COINS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_blinds : rule.BLINDS ⦃ r => r.val = 2 ^ 11 ⦄ := by unfold rule.BLINDS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_blind_target : rule.BLIND_TARGET ⦃ r => r.val = 2 ^ 12 ⦄ := by unfold rule.BLIND_TARGET; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_blind_wire : rule.BLIND_WIRE ⦃ r => r.val = 2 ^ 13 ⦄ := by unfold rule.BLIND_WIRE; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_verdict_target : rule.VERDICT_TARGET ⦃ r => r.val = 2 ^ 14 ⦄ := by unfold rule.VERDICT_TARGET; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_verdict_view : rule.VERDICT_VIEW ⦃ r => r.val = 2 ^ 15 ⦄ := by unfold rule.VERDICT_VIEW; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_outsider_pads : rule.OUTSIDER_PADS ⦃ r => r.val = 2 ^ 16 ⦄ := by unfold rule.OUTSIDER_PADS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_last_mask : rule.LAST_MASK ⦃ r => r.val = 2 ^ 17 ⦄ := by unfold rule.LAST_MASK; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_round_view : rule.ROUND_VIEW ⦃ r => r.val = 2 ^ 18 ⦄ := by unfold rule.ROUND_VIEW; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_join_ends : rule.JOIN_ENDS ⦃ r => r.val = 2 ^ 20 ⦄ := by unfold rule.JOIN_ENDS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_loose_masks : rule.LOOSE_MASKS ⦃ r => r.val = 2 ^ 22 ⦄ := by unfold rule.LOOSE_MASKS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_row_weights : rule.ROW_WEIGHTS ⦃ r => r.val = 2 ^ 23 ⦄ := by unfold rule.ROW_WEIGHTS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_covers : rule.COVERS ⦃ r => r.val = 2 ^ 24 ⦄ := by unfold rule.COVERS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_short_sums : rule.SHORT_SUMS ⦃ r => r.val = 2 ^ 32 ⦄ := by unfold rule.SHORT_SUMS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_tie_slots : rule.TIE_SLOTS ⦃ r => r.val = 2 ^ 33 ⦄ := by unfold rule.TIE_SLOTS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_checks : rule.CHECKS ⦃ r => r.val = 2 ^ 36 ⦄ := by unfold rule.CHECKS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_open_from_all : rule.OPEN_FROM_ALL ⦃ r => r.val = 2 ^ 37 ⦄ := by unfold rule.OPEN_FROM_ALL; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_early_rows : rule.EARLY_ROWS ⦃ r => r.val = 2 ^ 39 ⦄ := by unfold rule.EARLY_ROWS; exact shl_one _ _ rfl (by norm_num)
@[step] theorem rule_names : rule.NAMES ⦃ r => r.val = 2 ^ 40 ⦄ := by unfold rule.NAMES; exact shl_one _ _ rfl (by norm_num)

@[simp] theorem sums_val : SUMS.val = 9 := by unfold SUMS; rfl
@[simp] theorem quotient_val : QUOTIENT_BITS.val = 43 := by unfold QUOTIENT_BITS; rfl
@[simp] theorem join_eq : Plan.JOIN = true := by unfold Plan.JOIN; rfl
@[simp] theorem verdict_eq : Plan.VERDICT = false := by unfold Plan.VERDICT; rfl
/-- The modulus q. -/
theorem moduli_zero (i : Usize) (h : i.val = 0) : Array.index_usize MODULI i
    ⦃ r => r.ring = .Residue ∧ r.check = .F ∧ r.value.val = q ∧ r.sums.val = 9 ∧ r.bits.val = 23 ∧ r.quotient.val = 43 ⦄ := by
  step as ⟨r, hr⟩
  simp only [hr, h, MODULI]
  simp [mldsa.ring.Q, q]
@[step] theorem mask_spec (n : Usize) (h : n.val < 64) : gr.mask n ⦃ r => r.val = 2 ^ n.val - 1 ⦄ := by
  unfold gr.mask
  step as ⟨a, ha⟩
  have : a.val = 2 ^ n.val := by
    rw [ha, Nat.one_shiftLeft, U64.size, U64.numBits]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)
  have := Nat.two_pow_pos n.val
  step as ⟨b, hb⟩
  omega

theorem cloneK (x : k.K) : k.K.Insts.CoreCloneClone.clone x = ok x := rfl
theorem cloneF (x : fq.F) : fq.F.Insts.CoreCloneClone.clone x = ok x := rfl
theorem cloneWide (x : k.Wide) : k.Wide.Insts.CoreCloneClone.clone x = ok x := rfl

end Refine.SeedEngine.Batch.Proof
