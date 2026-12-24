import Refine.FrazilRobust.Proof.Ahead.End
import Refine.Frazil.Proof.Draw.Modulus
/-! # Kits and coins enter the memory -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Batch (at_vec packedBits bits_spec point_spec)
open Refine.Frazil.Proof (CIRCLE_val largeP_spec cells_spec)
open Refine.Frazil.Draw (new_spec add_spec scaled_spec)
open _root_.MoulinTables.Two (near)

/-- The number with the bits of lane i in m planes of w words. -/
def bitsAt (m w : ℕ) (v : List U64) (i : ℕ) : ℕ := ∑ c ∈ Finset.range m with bit v (64 * (c * w) + i), 2 ^ c
theorem bitsAt_lt (m w v i) : bitsAt m w v i < 2 ^ m := Nat.geomSum_lt le_rfl fun _ h => Finset.mem_range.1 (Finset.mem_filter.1 h).1
theorem point_eq (x : Slice U64) (m i : Usize) {w} (hm : Degree m.val) (hx : x.val.length = m.val * w) (hw : w < 2 ^ 20) (hi : i.val < 64 * w) :
    ahead.point x m i ⦃ b => b.val = bitsAt m.val w x.val i.val ⦄ := by
  refine spec_mono (point_spec x m i w hm hx hw hi) fun b h => SeedEngine.Proof.inE_inj hm h.1 (bitsAt_lt ..) ?_
  rw [h.2, inE, SeedEngine.Proof.digits_eq _ (bitsAt_lt ..), lane]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [bitsAt, Frazil.Proof.testBit_sum]; simp [Finset.mem_range.1 hc]
theorem P_pos : 0 < P := by decide
theorem low64 {x : ℕ} (h : x < P) : (⟨.ofNat 64 x⟩ : U64).val = x := Nat.mod_eq_of_lt (h.trans (by decide))
theorem modulus_spec (W : Words64) : (seed_engine.large.P >>= frazil.draw.Modulus.new) ⦃ x => IsModulus x P ⦄ :=
  spec_bind largeP_spec fun x h => h ▸ new_spec W x (by rw [h]; decide) (by rw [h]; decide)
theorem raise_spec {x} (hx : IsModulus x P) (u v k : U64) {n} (hu : u.val < P) (hk : k.val = 2 ^ n) (hv : v.val < 2 ^ n) :
    (frazil.draw.Modulus.scaled x v k >>= frazil.draw.Modulus.add x u) ⦃ r => r.val = (u.val + near P (v.val : ZMod (2 ^ n))) % P ⦄ :=
  spec_bind (scaled_spec hx v k (by rw [hk]; positivity)) fun s hs => spec_mono (add_spec hx u s hu (hs ▸ Nat.mod_lt _ (by decide))) fun r hr => by
    rw [hr, hs, near, ZMod.val_cast_of_lt hv, Nat.add_mod_mod, hk]
theorem told_of {t : items.Told} {x : ℕ × ℕ} (h : toldIn t = x) : (⟨⟨.ofNat 32 x.1⟩, ⟨.ofNat 128 x.2⟩⟩ : items.Told) = t := by
  subst h; cases t; congr 1 <;> exact low_self _

variable [X : Ext] [L : Laws]
/-- The replies and the verdict bits that kits read are in. -/
def Verdicts (b : Bench) (r : Run) (Y : Layout) : Prop := let s := b.work.source
  Replied s Y r.store.publics.val.length (heardIn r.store.publics) ∧ (∀ y < s.order.kits.val, (toldOf (heardIn r.store.publics) s Y y).1 < 2 ^ 22) ∧
    ∀ l ∈ Y.kits.val.zipIdx, ∀ w ∈ l.1.verdicts.val, HasBits r b.degree (inSlotOf s.order.kits.val s.slots.val l.2) w

theorem kit_spec (W : Words64) {b : Bench} (R : Row b.group.profile b.holder.keys.terms) (I : IsSource b.group b.work.source) (m y : Usize)
    (hm : m.val = b.degree) (r : Run) {Y} (S : Shaped b.work.source Y) (V : Verdicts b r Y) (hy : y.val < b.work.source.order.kits.val) :
    ahead.kit b.group.profile m (Y, b.work.source, r) y ⦃ k => k = { kitOf b r Y y.val with mask := 0#u64 } ∧
      Sized 128 (2 ^ deg b.group.profile) k.bits.val ∧ k.told.shown.val = (toldOf (heardIn r.store.publics) b.work.source Y y.val).1 ⦄ := by
  have N := counts_of W R.robust I
  have := N.kits; have := N.slots; have := R.m
  have deg : b.degree = deg b.group.profile := R.deg
  unfold ahead.kit ahead.kit_loop
  simp only [uncurry_apply_pair]
  refine spec_bind ((((L.sources W).2.2.2 _ R.robust).2.2 _ I).2.2.2.2 y (by omega)).1 fun k hk => ?_
  have lk : k.val < Y.kits.val.length := by rw [hk, S.slots.2]; exact lt_min (Nat.mod_lt _ N.slots.1) ((Nat.mod_le ..).trans_lt hy)
  have lv := (S.kits _ (List.getElem_mem lk)).2.2
  have bits := V.2.2 (_, k.val) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lk))
  dsimp only at bits
  have inside : y.val / b.work.source.slots.val < inSlotOf b.work.source.order.kits.val b.work.source.slots.val k.val := by
    rw [hk]; exact in_slot N.slots.1 hy
  have := slot_le b.work.source.order.kits.val _ k.val N.slots.1
  rw [at_vec _ k lk, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_bind (cells_spec _) fun c hc => ?_
  step as ⟨z, hz, lz⟩
  refine spec_bind (cells_spec _) fun c' hc' => ?_
  rw [R.cells] at hc hc'
  refine spec_bind (SeedEngine.Proof.Roots.rewrite_loop _ (fun j (v : U8) => ∀ w ∈ Y.kits.val[k.val].verdicts.val[j]?, v.val =
    bitsAt m.val ((packedBits r.store.points w).length / m.val) (packedBits r.store.points w) a.val) _ _ (by scalar_tac) ?_ ?_) fun v ⟨l, p⟩ => ?_
  · rintro j it it' x hj en l -
    have h := bits _ (List.getElem_mem (show j.val < _ by omega))
    simp only [ahead.kit_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_vec _ j (show j.val < Y.kits.val[k.val].verdicts.val.length by omega)]
    refine spec_bind (bits_spec r _ h.1) fun s hs => spec_bind (point_eq s m a (hm ▸ deg ▸ R.degree) (by rw [hs, hm]; exact h.2) (by omega)
      (by omega)) fun u hu => ?_
    simp only [at_mut x j (by omega), bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨u, fun w hw => ?_, rfl⟩
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    rw [hu, hs, h.2, hm, Nat.mul_div_cancel_left _ (by omega)]
  · rintro it it' x en
    simp only [ahead.kit_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
  refine spec_bind (((L.describes W _ _ r _ _ _ _ (L.hearing.1 r) R.robust I y).1 Y S).2.1 hy V.1) fun t ht => (spec_ok _).2 ⟨?_, ⟨l.trans hc', fun x hx => ?_⟩, by rw [← ht]; rfl⟩
  · simp only [kitOf, told_of ht, ← hk, List.getElem?_eq_getElem lk, Option.elim]
    congr 1
    refine toVec_of (List.ext_getElem (by simp; omega) fun j h1 h2 => ?_)
    rw [List.getElem_map, ← getElem!_pos, ← low_self v.val[j]!, p j (by omega) _ (List.getElem?_eq_getElem (by omega)), hm, ha]; rfl
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show x ∈ v.val from hx)
    rw [← getElem!_pos, p j (by omega) _ (List.getElem?_eq_getElem (by omega)), ← deg, ← hm]; exact bitsAt_lt ..

/-- The batch as it enters the memory. -/
def entered (b : Bench) (r : Run) (Y : Layout) (g : Digest) : stock.Held := let o := b.work.source.order
  ⟨g, b.work.source, vec (.replicate o.attempts.val none), vec ((List.range o.kits.val).map fun y => some (kitOf b r Y y, .Free)),
    vec (.replicate o.coins.val true), true⟩
theorem hold_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) (C : Core b) (st : stock.Stock) (hs : st.val = b.shelf) (r : Run) {Y}
    (S : Shaped b.work.source Y) (V : Verdicts b r Y) (lk : b.work.kits.val.val.length = b.work.source.order.kits.val) (g) (z) :
    Ahead.hold { b.work with digest := g, stage := z } b.holder st r Y ⦃ A st' => A = { b.work with digest := g, stage := z, kits := ⟨vec []⟩ } ∧
      st'.val = b.shelf ++ [entered b r Y g] ∧ FitHeld b.group (entered b r Y g) ⦄ := by
  have R := holder_row H
  have I : IsSource b.group b.work.source := C.source.1
  have N := counts_of W R.robust I
  have := N.kits; have := N.attempts; have := N.coins; have : st.val.length ≤ 64 := hs ▸ C.shelf.1
  unfold Ahead.hold Ahead.hold_loop Ahead.stock Ahead.stock_loop0 Ahead.stock_loop1
  simp only [group_eq, bind_tc_ok, source_clone, wipe_kits]
  refine spec_bind (small_m R) fun e he => ?_
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec items.Kit) => v.val = (List.range k).map (fun y => { kitOf b r Y y with mask := 0#u64 }) ∧
    ∀ y < k, Sized 128 (2 ^ deg b.group.profile) (kitOf b r Y y).bits.val ∧
      (kitOf b r Y y).told.shown.val = (toldOf (heardIn r.store.publics) b.work.source Y y).1) _ _ _ _ (by simp) (by simp) ?_
      fun it it' v en h => by simp only [Ahead.hold_loop.body, en, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, by exact h⟩) fun made hm => ?_
  · rintro i it it' v hi en ⟨hv, fit⟩
    simp only [Ahead.hold_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (kit_spec W R I e.m i (he.trans R.deg.symm) r S V hi) ?_
    rintro _ ⟨rfl, h⟩
    rw [push_eq v _ (by rw [hv]; simp; omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [toVec_val (by rw [hv]; simp; omega), hv, List.range_succ, List.map_append]; rfl, Nat.forall_lt_succ_right.2 ⟨fit, h⟩⟩
  obtain ⟨hm, fit⟩ := hm
  rw [← bind_assoc]
  refine spec_bind (modulus_spec W) fun x hx => ?_
  have mask (y) : (kitOf b r Y y).mask.val = (b.work.kits.val.val[y]!.mask.val + near P ((toldOf (heardIn r.store.publics) b.work.source Y y).1 : ZMod (2 ^ 22))) % P :=
    low64 (Nat.mod_lt _ P_pos)
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec items.Kit × alloc.vec.Vec (Option (items.Kit × stock.Mark))) => v.1.val.length = made.val.length ∧
    (∀ y, k ≤ y → v.1.val[y]? = made.val[y]?) ∧ v.2.val = (List.range k).map fun y => some (kitOf b r Y y, .Free))
    (fun v => v.val = (List.range b.work.source.order.kits.val).map fun y => some (kitOf b r Y y, .Free)) _ _ _ (by simp) (by simp) ?_
      fun it it' v en h => by simp only [Ahead.stock_loop0.body, en, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, by exact h.2.2⟩) fun kits hk => ?_
  · rintro i it it' ⟨u, v⟩ hi en ⟨lu, hu, hv⟩
    dsimp only at lu hu hv hi
    obtain ⟨li, at'⟩ := List.getElem?_eq_some_iff.1 ((hu _ le_rfl).trans (show _ = some { kitOf b r Y i.val with mask := 0#u64 } by simp [hm, hi]))
    simp only [Ahead.stock_loop0.body, en, bind_tc_ok, uncurry_apply_pair, at_mut u i li, at', unwrap_eq, at_vec b.work.kits.val i (by omega), ahead.masked,
      lift_eq, take_vec, bind_assoc]
    refine spec_bind (Batch.shl_spec _ (by simp)) fun c hc => ?_
    rw [← bind_assoc]
    refine spec_bind (raise_spec hx _ _ c (C.kits _ (List.getElem_mem _)) (n := 22) (hc.trans (by rw [CIRCLE_val])) (by rw [U32.cast_U64_val_eq, (fit _ hi).2]; exact V.2.1 _ hi)) fun w hw => ?_
    rw [U32.cast_U64_val_eq, (fit _ hi).2] at hw
    rw [push_eq v _ (by rw [hv]; simp; omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using lu, fun y hy => by simp [← hu y (by omega), show i.val ≠ y by omega], ?_⟩
    rw [toVec_val (by rw [hv]; simp; omega), hv, List.range_succ, List.map_append, show w = (kitOf b r Y i.val).mask from UScalar.eq_of_val_eq (by
      rw [hw, mask, getElem!_pos b.work.kits.val.val i.val])]
    rfl
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (Option stock.Ready)) => v.val = List.replicate k none)
    (fun v => v.val = List.replicate b.work.source.order.attempts.val none) _ _ _ (by simp) (by simp) ?_
      fun it it' v en h => by simp only [Ahead.stock_loop1.body, en, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, by exact h⟩) fun none' hn => ?_
  · rintro i it it' v hi en hv
    simp only [Ahead.stock_loop1.body, en, bind_tc_ok, uncurry_apply_pair, push_eq v _ (by rw [hv]; simp; omega)]
    exact (spec_ok _).2 ⟨_, rfl, by rw [toVec_val (by rw [hv]; simp; omega), hv, List.replicate_succ']⟩
  step as ⟨coins, hc⟩
  rw [push_eq st _ (by omega), bind_tc_ok]
  refine (spec_ok _).2 ⟨rfl, by rw [toVec_val (by simp; omega), hs, toVec_of hk, toVec_of hn, toVec_of hc]; rfl, I, ?_, ?_, ?_⟩ <;>
    simp only [entered] <;> rw [toVec_val (by simp; omega)]
  · simp
  · refine ⟨by simp, fun k hk => ?_⟩
    obtain ⟨y, hy, ⟨⟩⟩ := List.mem_map.1 hk
    have hy := List.mem_range.1 hy
    exact ⟨by rw [mask]; exact Nat.mod_lt _ P_pos, (fit y hy).1, (fit y hy).2 ▸ V.2.1 y hy⟩
  · simp

end Refine.FrazilRobust.Proof.Ahead
