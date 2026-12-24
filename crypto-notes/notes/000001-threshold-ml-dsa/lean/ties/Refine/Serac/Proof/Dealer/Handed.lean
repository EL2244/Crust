import Refine.Serac.Proof.Dealer.Take
/-! # The digest beside a report -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open Refine.NunatakCores (bodyOf Untorn)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open Common (Bytes)

theorem of_spec (kid : Array U8 64#usize) (j : U8) (v : Slice U8) : dealer.handed.of kid j v ⦃ r =>
    bytes r.val.val = digest "serac/handed" (bytes kid.val ++ le 1 j.val ++ bytes v.val) ⦄ := by
  unfold dealer.handed.of
  simp only [lift, bind_tc_ok]
  refine spec_bind (digest_spec "serac/handed" _ ⟨by decide +kernel, by decide +kernel⟩) fun a ha => ?_
  simp only [zeroize.Zeroizing.new, spec_ok]
  rw [ha, le_one]
  simp [joined, parts, Array.make, bytes]

theorem handed_spec (W : Words64) (sh : Share) (f : FitShare sh) : dealer.handed.handed sh ⦃ r => bytes r.val.val = handedOf sh ⦄ := by
  have big := umax W
  have := vectorBytes_le f.group.row
  have me : sh.me.val < 256 := by have := f.me; have := f.group.row.sizes; omega
  unfold dealer.handed.handed
  step with vector_bytes_spec W f.group.row as ⟨n, hn⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new,
    lift, bind_tc_ok, uncurry_apply_pair]
  step with put_vectors_spec W sh (alloc.vec.Vec.with_capacity _ n) f (by simp [alloc.vec.Vec.with_capacity]) as ⟨w, hw⟩
  refine spec_mono (of_spec _ _ _) fun r hr => ?_
  rw [hr, deref_val, hw, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show sh.me.val < 2 ^ UScalarTy.U8.numBits from me), handedOf]
  simp [alloc.vec.Vec.with_capacity]

theorem matched_spec (W : Words64) (d) (dealt : Slice U8) (j : Usize) (h : Slice U8) : dealer.handed.matched d dealt j h ⦃ r =>
    (r = true ↔ Untorn "serac/string" (bytes dealt.val) ∧ Matched d (bodyOf (bytes dealt.val)) j.val (bytes h.val)) ⦄ := by
  have big := umax W
  unfold dealer.handed.matched
  refine whole_cut _ (by constructor <;> decide) dealt _ _ _ (fun c => (spec_ok _).2 ⟨nofun, fun h => (c h.1).elim⟩) fun len u c hlen hu => ?_
  simp only [show Untorn "serac/string" (bytes dealt.val) from c, true_and, show bodyOf (bytes dealt.val) = bytes u.val from hu.symm]
  clear hu c dealt
  step with group_bytes as ⟨i, e⟩
  split
  · exact (spec_ok _).2 ⟨nofun, fun h => by have := h.1; rw [bytes_length] at this; scalar_tac⟩
  have hl : 4645 < u.val.length := by scalar_tac
  step with group_bytes as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨s0, _, _⟩
  simp only [ct.open_slice, bind_tc_ok]
  step with group_bytes as ⟨i3, e3⟩
  step as ⟨y, hy⟩
  have hy : y = u.val[4645]! := by rw [hy, getElem!_pos u.val _ hl]; simp [e3]
  step with group_bytes as ⟨i4, e4⟩
  step as ⟨s, hs, _⟩
  have hs : s.val = u.val.take 4645 := by rw [hs, e4]; simp [List.slice]
  step with kid_spec d s as ⟨kid, hk⟩
  step with group_bytes as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨v, hv, _⟩
  have hv : v.val = u.val.drop 4646 := by rw [hv, show i6.val = 4646 by omega]
  step with of_spec kid y v as ⟨own, ho⟩
  have rest : (bytes u.val).drop 4645 = le 1 y.val ++ bytes v.val := by
    rw [← bytes_drop, List.drop_eq_getElem_cons hl, hv, hy, getElem!_pos u.val _ hl, le_one]; rfl
  rw [hk, hs, bytes_take, List.append_assoc, ← rest] at ho
  rw [Matched, ← ho, at_eq _ hl, ← hy, bytes_length]
  simp only [lift, bind_tc_ok]
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun a => absurd (UScalar.eq_of_val_eq ((U8.cast_Usize_val_eq y).trans a.2.1)) ‹_›⟩
  rename_i same
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, full_slice, bind_tc_ok]
  step with same_spec as ⟨r, hr⟩
  rw [hr, ← bytes_inj, to_slice_val, ← same, U8.cast_Usize_val_eq]
  simp [hl, eq_comm]

theorem number_of {d b} {sh : Share} (f : FitShare sh) (R : Repeats d b sh) : 4645 < b.length ∧ (b[4645]!).val = sh.me.val := by
  have me : sh.me.val < 256 := by have := f.me; have := f.group.row.sizes; omega
  have l : 4645 < b.length := by
    have := congrArg List.length R.2
    simp only [List.length_drop, List.length_append, le_length] at this
    omega
  have : b[4645]! = (b.drop 4645)[0]! := by simp
  rw [this, R.2]
  exact ⟨l, by simp [le, Fin.ofNat, Nat.mod_eq_of_lt me]⟩
theorem handsDigest : HandsDigest := fun W => ⟨handed_spec W, matched_spec W,
  fun d b sh f R => ⟨(number_of f R).1, (number_of f R).2, by rw [handedOf, R.1, R.2, List.append_assoc]⟩, fun d b j sh f M => by
    by_cases e : digest "serac/dealt" (bytes d.val ++ b.take 4645) ++ b.drop 4645 = bytes sh.group.kid.val ++ le 1 sh.me.val ++ vectors sh
    · obtain ⟨e1, e2⟩ := List.append_inj (e.trans (List.append_assoc ..)) (by simp [digest, Mldsa.read])
      exact .inl ⟨⟨e1.symm, e2⟩, M.2.1.symm.trans (number_of (d := d) f ⟨e1.symm, e2⟩).2⟩
    · exact .inr ⟨e, M.2.2.symm⟩⟩

end Refine.Serac.Proof.Dealer
