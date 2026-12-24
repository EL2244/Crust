import Refine.MoulinCore.Proof.Fips.Key
import Refine.MoulinCore.Proof.Pick.Filter
import Refine.MoulinCore.Proof.Pick.Pure
import Refine.MoulinCore.Proof.Pick.Ranks
open Common Moulin.Proof
/-! # The choice of the offset and the challenge -/
namespace Refine.Moulin.Steer
open Rust moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP Shared.Games moulin_core
open Shared.Gauss (conj)
variable {t : pick.OffsetTable} {A : Mat} {P : Digits} {r : Row}

theorem narrow (k : U64) (h : k.val < 8192) : (UScalar.cast .Usize k).val = k.val := by
  simpa only [Std.lift, spec_ok] using UScalar.cast_inBounds_spec .Usize k (by scalar_tac)

theorem pick_clone (p : pick.Pick) : pick.Pick.Insts.CoreCloneClone.clone p = ok p := by
  obtain ⟨a, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 p.ctilde fun _ _ => rfl)
  obtain ⟨c, e1, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 p.c fun _ _ => rfl)
  obtain ⟨d, e2, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 p.cc fun _ _ => rfl)
  obtain ⟨v, e3, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := p.w1.slice) fun _ _ => rfl)
  simp only [pick.Pick.Insts.CoreCloneClone.clone, alloc.vec.CloneVec.clone, e, e1, e2, e3, bind_tc_ok, ← h, Std.lift,
    core.clone.impls.CloneUsize.clone]

/-- The offset as a vector. -/
theorem shift_spec (p : pick.Pick) (k : Fin 8192) (hk : p.offset.val = k.val) :
    pick.Pick.impl.offset p ⦃ y => IntsAre y.val (shiftInt k) ⦄ := by
  have := k.isLt
  have hN := N_val
  unfold pick.Pick.impl.offset
  simp only [LEN_L_eq, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun y ⟨hy, ly⟩ => ?_
  replace ly : y.val.length = 1280 := ly
  step as ⟨i1, h1⟩
  refine spec_bind (Pₘ := fun s : I64 => s.val = if k.val % 512 < 256 then 1 else -1) ?_ fun s hs => ?_
  · split <;> rename_i c <;> simp only [UScalar.lt_equiv, h1, hN, hk] at c
    · exact (spec_ok _).2 (if_pos c).symm
    · exact (spec_ok _).2 (if_neg c).symm
  step as ⟨i3, h3⟩
  rw [hN, hk] at h3
  have l3 : i3.val < y.val.length := by omega
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec y i3 l3) ?_
  rintro ⟨_, back⟩ ⟨-, rfl⟩
  simp only [uncurry_apply_pair]
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have l1 : (y.set i3 s).val.length = 1280 := by rw [alloc.vec.Vec.set_val_eq, List.length_set, ly]
  have l5 : i5.val < (y.set i3 s).val.length := by omega
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec _ i5 l5) ?_
  rintro ⟨_, back⟩ ⟨-, rfl⟩
  refine (spec_ok _).2 ((map_ofFn _ _ _).2 ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set, l1], fun m => ?_⟩)
  have := m.isLt
  rw [alloc.vec.Vec.set_val_eq, set_get _ _ _ _ l5, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ l3, shiftInt,
    getElem!_pos y.val m.val (by omega), h5, h4, h3, hN, hk]
  simp only [hy, List.getElem_replicate]
  split_ifs at hs ⊢ <;> first | omega | rfl

variable [X : moulin_core.Ext]
theorem attempt_spec (ht : TableIs t A) (mu : Array U8 64#usize) (x : Slice U16) (hx : Phased x.val P) (k : Usize)
    (kk : Fin 8192) (hk : k.val = kk.val) {ct : Bytes} (e : ct = take 48 (X.H (Rust.bytes mu.val ++ w1Encode (bucket (moved A P kk))))) :
    pick.pick_at t mu x k ⦃ o => (o = none ∧ ¬ Moulin.Proof.Filter (sampleInBall (X.H ct))) ∨
      ∃ p, o = some p ∧ Moulin.Proof.Filter (sampleInBall (X.H ct)) ∧ PickIs A P p ⟨kk, ct, sampleInBall (X.H ct)⟩ ⦄ := by
  unfold pick.pick_at
  refine spec_bind (phases_spec ht x hx k kk hk) fun v hv => ?_
  refine spec_bind (buckets_spec v.deref ((deref_val v).symm ▸ hv)) fun w1 h1 => ?_
  refine spec_bind (widened_spec w1.deref ((deref_val w1).symm ▸ h1)) fun u hu => ?_
  refine spec_bind (Fips.ctilde_spec mu (w1 := u.deref) ((deref_val u).symm ▸ hu)) fun a ha => ?_
  rw [← e] at ha
  refine spec_bind (Fips.ball_spec a) fun c hc => ?_
  rw [ha] at hc
  refine spec_bind (self_product_spec hc fun i => ?_) fun cc hcc => spec_bind (passes_spec hcc (times_le _)) fun b hb => ?_
  · rcases Fips.ball_entry (X.H ct) i with z | z | z <;> rw [z] <;> norm_num
  split <;> rename_i cb
  · exact (spec_ok _).2 (.inr ⟨_, rfl, hb.1 cb, hk, h1, ha, by dsimp only; exact hc, by dsimp only; exact hcc⟩)
  · exact (spec_ok _).2 (.inl ⟨rfl, fun h => cb (hb.2 h)⟩)

/-- pick gives the model's choice, or none where the model gives none. -/
theorem steer_spec (ht : TableIs t A) (hr : r.near = 122) {near : I32} (hn : near.val = 122) (mu : Array U8 64#usize)
    (x : Slice U16) (hx : Phased x.val P) :
    pick.pick t near mu x ⦃ o => Option.Rel (PickIs A P) o (steerOf r X.H A (Rust.bytes mu.val) P) ⦄ := by
  unfold pick.pick pick.pick_loop steerOf
  refine spec_bind (scores_spec ht x hx hn) fun s hs => ?_
  refine span_exit _ 16 (fun j (fl : U64) => fl.val = floor (scores A P) j ∧
    ∀ i : Fin 16, i.val < j → ¬ Moulin.Proof.Filter (chalAt r X.H A (Rust.bytes mu.val) P i)) _ _ _ (by unfold pick.RANKED; rfl) (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro j it it' fl hj e ⟨h1, h2⟩
    unfold pick.pick_loop.body
    dsimp only; rw [e, OFFSETS_eq]; simp only [bind_tc_ok]
    refine spec_bind (next_rank_spec s.deref ((deref_val s).symm ▸ hs) fl (by omega) h1) fun u hu => ?_
    simp only [Std.lift, bind_tc_ok]
    have c2 : (UScalar.cast .U64 8192#usize).val = 8192 := by scalar_tac
    have b := rank_lt A P (nth (scores A P) j.val)
    have at_j := attempt_spec ht mu x hx (kk := least r A P ⟨j, hj⟩) (ct := tildeAt r X.H A (Rust.bytes mu.val) P ⟨j, hj⟩)
      (e := rfl)
    step as ⟨k, hk⟩
    rw [c2, hu, rank_mod] at hk
    have lt := (nth (scores A P) j.val).isLt
    refine spec_bind (at_j _ ((narrow k (by omega)).trans (by rw [hk, least_eq hr]))) ?_
    rintro _ (⟨rfl, no⟩ | ⟨p, rfl, yes, hp⟩)
    · refine spec_bind (Pₘ := fun f : U64 => f.val = u.val + 1) (by clear at_j no h2; step as ⟨f, hf⟩; exact hf) fun f hf => ?_
      refine (spec_ok _).2 (.inl ⟨_, rfl, by rw [hf, hu, floor], fun i hi => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | eq
      · exact h2 i lt
      · rw [show i = ⟨j, hj⟩ from Fin.ext eq]; exact no
    · refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [first_some (c := chalAt r X.H A (Rust.bytes mu.val) P) (j := ⟨j, hj⟩) (by rw [chalAt]; exact yes) h2]
      exact .some hp
  · rintro it fl e ⟨-, h2⟩
    unfold pick.pick_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [first_none fun i => h2 i i.isLt]
    exact .none
end Refine.Moulin.Steer
