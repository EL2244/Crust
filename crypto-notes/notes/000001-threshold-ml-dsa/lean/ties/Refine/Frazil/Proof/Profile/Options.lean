import Refine.Frazil.Proof.Profile.Rows
/-! # Guards and levers -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open Refine.SeedEngine.Proof
variable {p : Profile}

theorem all_levers_spec (p : Profile) :
    levers.Profile.with_all_levers p ⦃ r => r = { p with levers := r.levers } ∧ r.levers.val = if p.f.val = 1 then 31 else 27 ⦄ := by
  have one : p.f = 1#usize ↔ p.f.val = 1 := by scalar_tac
  unfold levers.Profile.with_all_levers levers.Profile.with_levers levers.SHARED levers.HALF levers.CUT levers.INDEX levers.ADDERS
  by_cases c : p.f.val = 1 <;> simp [one, c, lift]
theorem widened_on (h : Tabled p) (U : U32) (w : U64) : sealed.widened p U w ⦃ r => r.val = widened p U.val ⦄ := by
  unfold sealed.widened widened
  rw [guarded_eq, bind_tc_ok]
  by_cases c : Guarded p <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, spec_ok]
  step
  rw [holds_eq, bind_tc_ok, if_pos rfl]
  exact all_on h
theorem guards_on (h : Tabled p) (U : U32) (w : U64) : sealed.guards p U w ⦃ r => r.val = guardsOf p U.val ⦄ := by
  unfold sealed.guards guardsOf
  split
  iterate 2
    rw [if_neg (by simp [Naming, *])]
    exact widened_on h U w
  rename_i S g
  step
  rw [holds_eq, bind_tc_ok, if_pos rfl, if_pos (naming_of g).1, (naming_of g).2.2, spec_ok]
theorem asked_on (h : Tabled p) (b : Slice U8) :
    sealed.asked p b ⦃ r => Matches (fun x y => x.1 = y.1 ∧ Tabled x.1 ∧ bytes x.2.val = y.2) r (asked p (bytes b.val)) ⦄ := by
  have big := usize_big
  have o : sealed.ORDER.val = 8 := by simp [sealed.ORDER]
  unfold sealed.asked
  split
  iterate 2
    rw [(asked_plain (by simp [Naming, *]) _).1, spec_ok]
    exact ⟨rfl, h, rfl⟩
  rename_i S g
  have n := (naming_of g).1
  rw [asked, if_neg (not_not.2 n)]
  step as ⟨i, hi⟩
  split
  · rw [spec_ok, if_pos (by simp; scalar_tac)]; rfl
  have hl : b.val.length = 12 := by scalar_tac
  rw [if_neg (by simp [hl])]
  step as ⟨x0, h0⟩
  step as ⟨i1, e1⟩
  step as ⟨x1, h1⟩
  step as ⟨i2, e2⟩
  step as ⟨x2, h2⟩
  step as ⟨i3, e3⟩
  step as ⟨x3, h3⟩
  simp only [lift, bind_tc_ok]
  generalize ev : core.num.U32.from_le_bytes _ = v
  have hv : v.val = number ((bytes b.val).drop 8) := by
    rw [← ev, u32_from_le]
    congr 1
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, eb⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11,
        b.val = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] := by
      match b.val, hl with
      | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11], _ => exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    simp [h0, h1, h2, h3, e1, e2, e3, o, eb, Array.make]
  rw [← hv]
  step with quorum_on h.sizes.2.2.2.2.1 v as ⟨q, hq⟩
  split
  · rw [if_pos (hq.1 ‹_›), sealed.Profile.with_guards, bind_tc_ok]
    step as ⟨s, hs⟩
    refine ⟨?_, Tabled.named h n (hq.1 ‹_›), by simp [hs, o, bytes]⟩
    exact congrArg (fun x : U32 => ({ p with guards := .Signers x } : Profile))
      (UScalar.eq_of_val_eq (show v.val = (BitVec.ofNat 32 v.val).toNat by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]))
  · rw [if_neg fun c => ‹¬ _› (hq.2 c), spec_ok]; rfl
theorem body_on (W : Words64) (p : Profile) (b : alloc.vec.Vec U8) (hb : b.val.length < 2 ^ 32) :
    sealed.body p b ⦃ r => Matches (bytes ·.val = ·) r (bodyOf p (bytes b.val)) ⦄ := by
  have := usize_max W
  unfold sealed.body
  split
  iterate 2
    rw [(asked_plain (by simp [Naming, *]) _).2, spec_ok]
    exact rfl
  rename_i S g
  rw [bodyOf, if_neg (not_not.2 (naming_of g).1), (naming_of g).2.2]
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun v hv => ?_
  split
  · rw [if_neg (by scalar_tac), spec_ok]
    exact (by rw [hv, bytes_append, to_slice_val, u32_to_le] : bytes v.val = _)
  · rw [if_pos (by scalar_tac), spec_ok]; rfl
theorem options_holds [Ext] : Options := fun W p => ⟨fun _ => rfl, fun _ => rfl, all_levers_spec p, pulls_spec p, is_guarded p, named_set_spec p,
  fun h => ⟨asked_on h, body_on W p, fun U w => ⟨widened_on h U w, guards_on h U w⟩⟩⟩

end Refine.Frazil.Proof
