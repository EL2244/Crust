import Refine.FrazilRobust.Proof.Watch.Base
import Refine.FrazilRobust.Proof.List.Ranges
import Refine.SeedEngine.Proof.Wire.Put
/-! # The items of a batch -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Watcher
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open frazil_robust.watch (Watch Next Kept Members Reading)
open Refine.FrazilRobust.Proof.Ahead
open Refine.FrazilRobust.Proof.Bureau hiding mem_rising rising_lt has_spec deref_val
open Refine.FrazilRobust.Proof.Lists (vec_tail slice_part)
open Refine.Frazil.Batch (at_vec at_slice take_next)
open Watching

variable [X : Ext] [L : Laws]
omit L in
/-- The call on sums or single keys that do not fit, on messages of the lengths that it reads. -/
def Misfits (g : Group) (w : Watch) : Prop := ∀ (late : Slice U8) (m : Slice (alloc.vec.Vec U8)), m.val.length = (all w).length →
  (if late.val = [] then ∀ x ∈ m.val, x.val.length = 32 * (g.profile.t.val * (g.profile.t.val + 1) / 2 * (audited w).length)
    else late.val.length = 32 ∧ ∀ x ∈ m.val, ∀ i < (audited w).length, (totalsAt g w (bytes x.val) i).isSome) →
  Leads (Watch.misfit w g late m) (Went g) (inside (misfit g w (bytes late.val) (owned m.val))) w

omit X L in
theorem put_commitment_spec (W : Words64) (x : Slice U16) (out : alloc.vec.Vec U8) (h : Sized 1536 (2 ^ 14) x.val) (ho : out.val.length < 2 ^ 60) :
    watch.put_commitment x out ⦃ r => bytes r.val = bytes out.val ++ pack 14 (nats x.val) ⦄ := by
  unfold watch.put_commitment watch.put_commitment_loop
  refine spec_bind (push_loop _ (fun i (y : U32) => y.val = (nats x.val)[i]!) _ _ rfl (by simp [h.1]) (fun i it it' v hi e => ?_) fun it it' v e => ?_) fun v hv => ?_
  · have hi : i.val < x.val.length := by simpa using hi
    exact ⟨ok (UScalar.cast .U32 x.val[i.val]), by simp only [watch.put_commitment_loop.body, e, bind_tc_ok, uncurry_apply_pair, at_slice _ i hi, lift_eq],
      (spec_ok _).2 (by simp [nats, hi])⟩
  · simp only [watch.put_commitment_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  have e : nats v.val = nats x.val := (map_of hv).trans (List.ext_getElem (by simp) fun i _ hi => by simp [List.getElem?_eq_getElem hi])
  have b := e ▸ bounded_of h
  exact spec_mono (SeedEngine.Proof.put_values_spec W out _ 14#usize ho (by rw [deref_val, ← nats_length, b.1]; decide) (by decide)
    fun y hy => b.2 _ (mem_nats (by simpa using hy))) fun r hr => by rw [hr, deref_val, e]; rfl

theorem done_spec (W : Words64) {g w} (K : Kept' g w) (lk : Locked w) (ls : w.sums.val.length = count w)
    (sh : w.shown.val.length = count w ∧ ∀ s ∈ w.shown.val, Sized 256 (2 ^ 17) s.val)
    (hs : ∀ x, some x ∈ w.sums.val → Sized 1280 q x.1.val ∧ Sized 1536 (2 ^ 14) x.2.val) : Watch.done w ⦃ y => Went g y (done w) w ⦄ := by
  have N : count w ≤ 128 := K.count
  let kept := w.sums.val.mapIdx fun y s => s.map fun x =>
    Kept.mk x.1 x.2 (digestOf (attemptDigest (bytes w.digest.val, y) (pack 14 (nats x.2.val)))) w.shown.val[y]!
  let pk (k : Kept) := pack 14 (nats k.w.val)
  have lk' : kept.length = count w := by rw [List.length_mapIdx, ls]
  let I (k : ℕ) (z : Watch × alloc.vec.Vec (Option Kept) × alloc.vec.Vec U8) : Prop :=
    (∃ S H, z.1 = { w with sums := S, shown := H } ∧ ∀ j ≥ k, S.val[j]? = w.sums.val[j]? ∧ H.val[j]? = w.shown.val[j]?) ∧
      z.2.1.val = kept.take k ∧ bytes z.2.2.val = (kept.take k).reduceOption.flatMap pk ∧ z.2.2.val.length ≤ 2688 * k
  unfold Watch.done Watch.done_loop
  refine spec_bind (index_loop _ I (I (count w)) _ _ _ (by simp) ⟨⟨_, _, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, rfl, rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨_, att, out⟩ hi e ⟨⟨S, H, rfl, same⟩, ha, ho, lo⟩
    have hi : i.val < w.sums.val.length := by simpa using hi
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 ((same _ le_rfl).1.trans (List.getElem?_eq_getElem hi))
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 ((same _ le_rfl).2.trans (List.getElem?_eq_getElem (by omega)))
    have la : att.val.length < 2 ^ 31 := by dsimp only at ha; rw [ha, List.length_take]; omega
    have next := take_next kept (show i.val < _ by omega)
    have far (x y) (j) (hj : j ≥ i.val + 1) : (S.set i x).val[j]? = w.sums.val[j]? ∧ (H.set i y).val[j]? = w.shown.val[j]? := by
      simpa [List.getElem?_set_ne (show i.val ≠ j by omega)] using same j (by omega)
    rw [List.getElem_mapIdx] at next
    simp only [Watch.done_loop.body, Watch.kept, e, bind_tc_ok, uncurry_apply_pair, at_mut _ i l1, at_mut _ i l2, e1, e2, core.option.Option.take, take_vec]
    dsimp only at ha ho lo
    rcases c : w.sums.val[i.val] with _ | x <;> rw [c] at next
    · simp only [branch_none, from_residual_eq, bind_tc_ok, uncurry_apply_pair, push_eq att _ la]
      exact (spec_ok _).2 ⟨_, rfl, ⟨_, _, rfl, fun j hj => ⟨(far none default j hj).1, (same j (by omega)).2⟩⟩, by rw [toVec_val (by simp; omega), ha, next]; rfl,
        by rw [next, ho]; simp [List.reduceOption], by dsimp only; omega⟩
    have z := (hs x (c ▸ List.getElem_mem hi)).2
    obtain ⟨x1, x2⟩ := x
    simp only [branch_some, bind_tc_ok, bind_assoc, uncurry_apply_pair]
    refine spec_bind (put_commitment_spec W _ out (by rw [deref_val]; exact z) (by omega)) fun u hu => ?_
    have lu : u.val.length = out.val.length + 2688 := by simpa [pack, z.1] using congrArg List.length hu
    refine spec_bind (vec_tail u _ (by simp; omega)) fun s es => spec_bind ((L.digests W).2.2.1 _ s) fun d hd => ?_
    rw [es, bytes_drop, hu, deref_val, List.drop_left' (by simp)] at hd
    simp only [bind_tc_ok, push_eq att _ la]
    exact (spec_ok _).2 ⟨_, rfl, ⟨_, _, rfl, far _ _⟩, by rw [toVec_val (by simp; omega), ha, next, ← digestOf_of hd, getElem!_pos _ _ (by omega)]; rfl,
      by rw [next, hu, ho]; simp [pk, List.reduceOption], by dsimp only; omega⟩
  · rintro it it' z e h
    simp only [Watch.done_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ls] using h⟩
  rintro ⟨_, att, out⟩ ⟨⟨S, H, rfl, -⟩, ha, ho, -⟩
  rw [← lk', List.take_length] at ha ho
  dsimp only at ha ho
  simp only [uncurry_apply_pair, source_clone, take_vec, bind_tc_ok]
  have lv : (vec kept).val = kept := toVec_val (by omega)
  refine (spec_ok _).2 ⟨by rw [toVec_of ha, ← bytesOf_of ho]; rfl, rfl, K.source, lv ▸ lk', fun k hk => ?_, lk.2.2.2⟩
  obtain ⟨i, hi, e⟩ := List.mem_mapIdx.1 (lv ▸ hk : some k ∈ kept)
  obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨(hs x (ex ▸ List.getElem_mem hi)).1, (hs x (ex ▸ List.getElem_mem hi)).2, by
    rw [getElem!_pos _ _ (by omega)]; exact sh.2 _ (List.getElem_mem _)⟩

end Refine.FrazilRobust.Proof.Watcher
