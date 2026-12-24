import Refine.RimeEarned.Proof.Session.Shared
import Refine.RimeEarned.Proof.View
import Refine.RimeEarned.Statement.Seated
/-! # The test on the set of a state -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {ρ : Row} {sx : signer.Signer} {a : Signer}
omit [rime_earned.Ext] in
theorem mirror_not (x : U64) : x.val + (~~~x).val = 2 ^ 64 - 1 := by
  have := x.hBounds
  show x.bv.toNat + (~~~x.bv).toNat = _
  rw [BitVec.toNat_not]
  have : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  simp only [UScalarTy.numBits] at *
  omega
theorem seated_eq (row : IsRow sx.g.row ρ) (p : ρ.base ≤ sx.i.val ∧ sx.i.val < ρ.base + ρ.N) (set mirror : U64) :
    session.seated sx set mirror = ok (if set.val + mirror.val = 2 ^ 64 - 1 ∧ ρ.Quorum set.val ∧ sx.i.val ∈ ρ.members set.val then .Ok () else .Err .Fault) := by
  suffices h : session.seated sx set mirror ⦃ (· = if set.val + mirror.val = 2 ^ 64 - 1 ∧ ρ.Quorum set.val ∧ sx.i.val ∈ ρ.members set.val then .Ok () else .Err .Fault) ⦄ by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists h; exact e
  have zN := row.sizes.N
  unfold session.seated
  refine spec_bind (first_party_spec row) fun i hi => ?_
  step as ⟨own, eo⟩
  have ei : sx.i.val = own.val + ρ.base := by omega
  have em' := mirror_not mirror
  simp only [lift, bind_tc_ok]
  split
  swap
  · next c => rw [if_neg fun k => c (UScalar.eq_of_val_eq (by omega))]; exact (spec_ok _).2 rfl
  next c1 =>
  replace c1 : set.val + mirror.val = 2 ^ 64 - 1 := by rw [c1]; omega
  refine spec_bind (quorum_spec row set) fun q hq => ?_
  split
  swap
  · next c => rw [if_neg fun k => c (hq.2 k.2.1)]; exact (spec_ok _).2 rfl
  next c2 =>
  step as ⟨i2, h2⟩
  have eb1 : (i2 &&& 1#u64).val = if set.val.testBit own.val then 1 else 0 := by
    rw [UScalar.val_and, h2, show (1#u64 : U64).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    split <;> rename_i c <;> simp at c <;> omega
  have em : sx.i.val ∈ ρ.members set.val ↔ set.val.testBit own.val := by
    rw [mem_members, ei, Nat.add_sub_cancel]; exact ⟨fun k => k.2.2, fun k => ⟨by omega, by omega, k⟩⟩
  split
  · next c =>
    have bit : set.val.testBit own.val := by
      by_contra k; rw [if_neg k, c] at eb1; cases eb1
    rw [if_pos ⟨c1, hq.1 c2, em.2 bit⟩]; exact (spec_ok _).2 rfl
  · next c => rw [if_neg fun k => c (UScalar.eq_of_val_eq (by rw [eb1, if_pos (em.1 k.2.2)]; rfl))]; exact (spec_ok _).2 rfl
theorem seated_ok (hs : IsSigner sx a) {set mirror n S} (h : HasSet set n S) (hm : set.val + mirror.val = 2 ^ 64 - 1) (e : a.g.ρ = n.ρ) (i : num n.seat 72 2 = a.i) :
    session.seated sx set mirror = ok (.Ok ()) := by
  obtain ⟨p1, p2, p3⟩ := hs.party
  rw [seated_eq hs.group.row ⟨by omega, by omega⟩, if_pos ⟨hm, by rw [p1, h.1, e, ← i]; exact h.2⟩]
omit [rime_earned.Ext] in
theorem seated_all : Seated := fun x ρ set mirror row p ne y b v s => by
  have off := seated_eq row p set mirror
  rw [if_neg ne] at off
  refine ⟨fun u f q m h => ?_, fun u gid ctx msg q m h => ?_, fun u q m h => ?_, fun u n q m h e c => ?_⟩
  · unfold session.Opened.refine session.refine_step respond.still_sound
    rw [array_ne, bind_tc_ok, if_neg (by simp)]
    cases v <;> simp only [h, s, q, m, off, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended, if_true, Bool.false_eq_true, if_false]
  · unfold session.Refined.reveal session.reveal_step respond.still_sound
    rw [array_ne, bind_tc_ok, if_neg (by simp)]
    cases v <;> simp only [h, s, q, m, off, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended, if_true, Bool.false_eq_true, if_false]
  · unfold session.Revealed.sign session.sign_step respond.still_sound
    rw [array_ne, bind_tc_ok, if_neg (by simp)]
    cases v <;> simp only [h, s, q, m, off, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended, if_true, Bool.false_eq_true, if_false]
  · unfold session.Flagged.respond session.respond_step session.responses respond.still_sound
    rw [array_ne, bind_tc_ok, if_neg (by simp)]
    cases v <;> simp only [h, s, q, m, e, c, off, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended, if_true, Bool.false_eq_true,
      if_false, Std.uncurry_apply_pair]
end Refine.RimeEarned
