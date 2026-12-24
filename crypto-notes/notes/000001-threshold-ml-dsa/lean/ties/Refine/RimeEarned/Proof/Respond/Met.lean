import Refine.RimeEarned.Proof.Respond.Tags
import Refine.RimeEarned.Proof.Only
/-! # The parties of the masks -/
noncomputable section
namespace Refine.RimeEarned.Resp
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {ρ : Row} {sx : signer.Signer}
theorem one_spec (row : IsRow sx.g.row ρ) (l : U16) (h : ρ.base ≤ l.val ∧ l.val - ρ.base < 64) :
    respond.one sx l ⦃ o => o.val = 2 ^ (l.val - ρ.base) ⦄ := by
  unfold respond.one
  refine spec_bind (first_party_spec row) fun b hb => spec_bind (U16.sub_spec (by omega)) fun i hi => ?_
  have ei : i.val = l.val - ρ.base := by have := hi.1; omega
  step as ⟨o, ho⟩
  rw [ho, Nat.shiftLeft_eq, Nat.one_mul, U64.size, U64.numBits, ei]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by simp; omega))
theorem others_any (row : IsRow sx.g.row ρ) (p : ρ.base ≤ sx.i.val ∧ sx.i.val < ρ.base + ρ.N) (set : U64) :
    respond.others sx set ⦃ v => nats v.val = (ρ.members set.val).erase sx.i.val ⦄ := by
  have n := row.sizes.N
  unfold respond.others
  refine spec_bind (first_party_spec row) fun b hb => spec_bind (U16.sub_spec (by omega)) fun i hi => ?_
  have ei : i.val = sx.i.val - ρ.base := by have := hi.1; omega
  step as ⟨o, ho⟩
  have eo : o.val = 2 ^ i.val := by
    rw [ho, Nat.shiftLeft_eq, Nat.one_mul, U64.size, U64.numBits]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by simp; omega))
  simp only [lift, bind_tc_ok]
  refine spec_mono (members_spec row _) fun v hv => ?_
  rw [hv]
  refine members_erase ρ (s := set.val) p.1 fun b hb => ?_
  have (o : U64) : (~~~o).val.testBit b = (decide (b < 64) && !o.val.testBit b) := by
    show (~~~o.bv).toNat.testBit b = _
    rw [BitVec.testBit_toNat, BitVec.getLsbD_not]; rfl
  rw [UScalar.val_and, Nat.testBit_and, this, eo, ← ei, Nat.testBit_two_pow]
  simp [hb, eq_comm]
/-- The parties that the masks have met are those of the set and the own party. -/
theorem met_only (row : IsRow sx.g.row ρ) (p : ρ.base ≤ sx.i.val ∧ sx.i.val < ρ.base + ρ.N) (set : U64) (lb z) :
    Only (respond.add_masks sx set lb z) fun r => r.1.2.val = set.val ||| 2 ^ (sx.i.val - ρ.base) := by
  have n := row.sizes.N
  unfold respond.add_masks
  refine .of (.spec (others_any row p set)) fun v hv => .of (.spec (one_spec row sx.i (by omega))) fun o ho => ?_
  have nd : (ρ.members set.val).Nodup := (members_rise _).imp Nat.ne_of_lt
  refine .of (Q := fun r => ∀ b, r.2.2.val.testBit b ↔ b = sx.i.val - ρ.base ∨ b + ρ.base ∈ nats v.val) ?_ ?_
  · unfold respond.add_masks_loop
    refine .index_loop _ (fun k (r : Slice Poly × Bool × U64) => ∀ b, r.2.2.val.testBit b ↔ b = sx.i.val - ρ.base ∨ b + ρ.base ∈ (nats v.val).take k)
      _ _ _ _ (by simp) (fun b => by simp [ho, Nat.testBit_two_pow, eq_comm]) ?_ ?_
    · rintro k it it' ⟨r, whole, met⟩ hk e h
      have hk : k.val < v.val.length := by simpa using hk
      have hk' : k.val < (nats v.val).length := by rwa [nats_length]
      unfold respond.add_masks_loop.body
      simp only [e, bind_tc_ok]
      refine .of (.spec (vec_index v k hk)) fun l hl => ?_
      have m : l.val ∈ ρ.members set.val := List.mem_of_mem_erase (by rw [hl, ← nats_at, ← hv]; exact get_mem hk')
      have m := mem_members.1 m
      refine .bind fun _ => .bind fun ⟨_, _⟩ => .of (.spec (one_spec (sx := ⟨sx.g, sx.i, sx.secret⟩) row l ⟨m.1, m.2.1⟩)) fun u hu => ?_
      simp only [lift, bind_tc_ok]
      refine .ok ⟨_, rfl, fun b => ?_⟩
      rw [take_succ_get _ _ hk', nats_at, ← hl, List.mem_append, List.mem_singleton, ← or_assoc, ← h b]
      show (met ||| u).val.testBit b ↔ _
      rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hu, Nat.testBit_two_pow, decide_eq_true_eq]
      exact or_congr_right (by omega)
    · rintro it it' ⟨r, whole, met⟩ e h
      unfold respond.add_masks_loop.body
      simp only [e, bind_tc_ok]
      exact .ok ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
  rintro ⟨r, whole, met⟩ h
  refine .ok (Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.2 ?_)
  show met.val.testBit b ↔ _
  rw [h b, hv, nd.mem_erase_iff, mem_members, Nat.add_sub_cancel, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
  have big (c : set.val.testBit b) : b < 64 := by
    by_contra k
    rw [Nat.testBit_lt_two_pow (set.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by simp only [UScalarTy.numBits]; omega)))] at c
    cases c
  exact ⟨fun c => c.elim (fun c => .inr c.symm) fun c => .inl c.2.2.2,
    fun c => c.elim (fun c => if d : b = sx.i.val - ρ.base then .inl d else .inr ⟨by omega, by omega, big c, c⟩) fun c => .inl c.symm⟩
theorem not_iff (m x : U64) : x = ~~~m ↔ x.val + m.val = 2 ^ 64 - 1 := by
  have e : m.val + (~~~m).val = 2 ^ 64 - 1 := by
    show m.bv.toNat + (~~~m.bv).toNat = _
    rw [BitVec.toNat_not]
    have : m.bv.toNat < 2 ^ 64 := m.bv.isLt
    try simp only [UScalarTy.numBits] at *
    omega
  exact ⟨fun c => by rw [c]; omega, fun c => UScalar.eq_of_val_eq (by omega)⟩
/-- The verdict on the second copy fails just if an attempt is masked and the parties of the masks do not fit the copy. -/
theorem named_only (row : IsRow sx.g.row ρ) (p : ρ.base ≤ sx.i.val ∧ sx.i.val < ρ.base + ρ.N) (set mirror : U64) (vw share)
    (ready : Slice (Option session.Ready)) (list : Slice Usize) :
    Only (respond.all_masked sx set mirror vw share ready list) fun r => r.2 = true ↔
      ((set.val ||| 2 ^ (sx.i.val - ρ.base)) + mirror.val = 2 ^ 64 - 1 ∨ ∀ j ∈ list.val, ∀ u, ready.val[j.val]? ≠ some (some u)) := by
  unfold respond.all_masked respond.all_masked_loop
  refine .index_loop _ (fun k (r : _ × Bool) => r.2 = true ↔
    ((set.val ||| 2 ^ (sx.i.val - ρ.base)) + mirror.val = 2 ^ 64 - 1 ∨ ∀ j ∈ list.val.take k, ∀ u, ready.val[j.val]? ≠ some (some u)))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨out, named⟩ hk e h
    have hk : k.val < list.val.length := by simpa using hk
    dsimp only at h
    unfold respond.all_masked_loop.body
    simp only [e, bind_tc_ok]
    refine .of (.spec (slice_index list k hk)) fun j hj => ?_
    refine .of (Q := fun o => ready.val[j.val]? = some o) (fun o eo => ?_) fun o eo => ?_
    · unfold Slice.index_usize at eo
      split at eo
      · exact absurd eo (by simp)
      · next y ey => cases Result.ok_injective eo; simpa using ey
    rw [take_succ_get _ _ hk, ← hj]
    cases o with
    | none =>
      refine .ok ⟨_, rfl, ?_⟩
      rw [List.forall_mem_append, List.forall_mem_singleton, eo]
      simpa using h
    | some u =>
      refine .bind fun _ => .bind fun lb => .of (Q := fun r => r.2.val = set.val ||| 2 ^ (sx.i.val - ρ.base)) ?_ ?_
      · unfold respond.masked
        refine .bind fun _ => .bind fun ⟨_, _⟩ => .of (met_only row p set lb _) ?_
        rintro ⟨⟨whole, met⟩, s2⟩ hm
        simp only [uncurry_apply_pair]
        split
        · exact .bind fun ⟨_, _⟩ => .bind fun _ => .ok hm
        · exact .ok hm
      rintro ⟨z, met⟩ hm
      have v : (named && decide (met = ~~~mirror)) = true ↔ ((set.val ||| 2 ^ (sx.i.val - ρ.base)) + mirror.val = 2 ^ 64 - 1 ∨
          ∀ i ∈ list.val.take k.val ++ [j], ∀ u, ready.val[i.val]? ≠ some (some u)) := by
        dsimp only at hm
        rw [Bool.and_eq_true, decide_eq_true_eq, not_iff, hm, h]
        exact ⟨fun c => .inl c.2, fun c => c.elim (fun c => ⟨.inl c, c⟩) fun c => absurd eo (c j (by simp) u)⟩
      simp only [uncurry_apply_pair, lift, bind_tc_ok]
      cases z with
      | none => exact .ok ⟨_, rfl, v⟩
      | some z => exact .bind fun _ => .ok ⟨_, rfl, v⟩
  · rintro it it' ⟨out, named⟩ e h
    unfold respond.all_masked_loop.body
    simp only [e, bind_tc_ok]
    exact .ok ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem own_in {set i : ℕ} (h : i ∈ ρ.members set) : set ||| 2 ^ (i - ρ.base) = set := Nat.eq_of_testBit_eq fun b => by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases c : i - ρ.base = b
  · rw [← c, (mem_members.1 h).2.2]; rfl
  · simp [c]
end Refine.RimeEarned.Resp
