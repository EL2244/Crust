import Refine.Serac.Proof.Dealer.Take
/-! # A string that comes again -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open Refine.NunatakCores (bodyOf Untorn)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open Common (Bytes)

/-- holds, where fits gives the truth of F. -/
theorem holds_of (W : Words64) (d) (sh : Share) (keys) (dealt : Slice U8) (f : FitShare sh) {F : Prop}
    (fits : Share.fits sh keys ⦃ r => (r = true ↔ F) ⦄) : dealer.holds.holds d sh keys dealt ⦃ r =>
      (r = true ↔ Untorn "serac/string" (bytes dealt.val) ∧ F ∧ Repeats d (bodyOf (bytes dealt.val)) sh) ⦄ := by
  have big := umax W
  unfold dealer.holds.holds
  refine whole_cut _ (by constructor <;> decide) dealt _ _ _ (fun c => (spec_ok _).2 ⟨nofun, fun h => (c h.1).elim⟩) fun len u c hlen hu => ?_
  simp only [show Untorn "serac/string" (bytes dealt.val) from c, true_and, show bodyOf (bytes dealt.val) = bytes u.val from hu.symm]
  clear hu c dealt
  step with group_bytes as ⟨i, e⟩
  split
  · refine (spec_ok _).2 ⟨nofun, fun h => ?_⟩
    have l := congrArg List.length h.2.2
    simp only [List.length_drop, List.length_append, bytes_length, le_length] at l
    scalar_tac
  have hl : 4645 < u.val.length := by scalar_tac
  step with group_bytes as ⟨i1, e1⟩
  step as ⟨s0, _, _⟩
  simp only [ct.open_slice, bind_tc_ok]
  step with group_bytes as ⟨i2, e2⟩
  step as ⟨s, hs, _⟩
  have hs : s.val = u.val.take 4645 := by rw [hs, e2]; simp [List.slice]
  step with kid_spec d s as ⟨kid, hk⟩
  rw [hs, bytes_take] at hk
  rw [array_ne, bind_tc_ok]
  split
  · rename_i other
    exact (spec_ok _).2 ⟨nofun, fun h => (of_decide_eq_true other (Aeneas.Std.Array.ext _ _ (bytes_injective (hk.trans h.2.1.symm)))).elim⟩
  rename_i same
  replace same : kid = sh.group.kid := by simpa using same
  refine spec_bind fits fun b hb => ?_
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => (‹¬ b = true› (hb.2 h.1)).elim⟩
  have := vectorBytes_le f.group.row
  have me : sh.me.val < 256 := by have := f.me; have := f.group.row.sizes; omega
  step with vector_bytes_spec W f.group.row as ⟨n, hn⟩
  step as ⟨m, hm⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new,
    lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)) fun v hv => ?_
  replace hv : v.val = [UScalar.cast .U8 sh.me] := by simpa [alloc.vec.Vec.with_capacity] using hv
  step with put_vectors_spec W sh v f (by simp [hv]) as ⟨w, hw⟩
  step with group_bytes as ⟨i3, e3⟩
  step as ⟨t, ht, _⟩
  step with same_spec as ⟨r, hr⟩
  rw [hr, ← bytes_inj, deref_val, hw, hv, ht, e3, Repeats, ← same, hk, push_byte sh.me me, bytes_drop]
  simp [hb.1 ‹_›, eq_comm]
theorem holdsString : HoldsString := fun W => ⟨fun d sh keys dealt f => ⟨fun h => holds_of W d sh keys dealt f (share_fits_spec W sh keys f h),
    fun h => spec_mono (holds_of W d sh keys dealt f (F := False) (by rw [(off_family sh keys h).1]; simp)) fun r hr => by simpa using hr⟩,
  fun k keys b sh h => ⟨h.2.1, by
    obtain ⟨fit, -, salt, -, e⟩ := h
    rw [e, dealtString, List.append_assoc, List.drop_left' (groupBytes_length (fit_kid fit.group salt))]⟩,
  fun d d' b b' sh B R => by
    by_cases e : bytes d'.val ++ b'.take 4645 = bytes d.val ++ b.take 4645
    · obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
      refine .inl ⟨Aeneas.Std.Array.ext _ _ (bytes_injective e1), ?_⟩
      rw [← List.take_append_drop 4645 b', e2, R.2, ← B.2, List.take_append_drop]
    · exact .inr ⟨e, R.1.symm.trans B.1⟩⟩

end Refine.Serac.Proof.Dealer
