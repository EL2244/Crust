import Refine.LargeEngine.Proof.Setup.Base
/-! # The first step of the run of pair keys -/
noncomputable section
namespace Refine.LargeEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs
set_option linter.unusedSimpArgs false

/-- The state and the message of a step. -/
def Sends (a : setup.Setup × alloc.vec.Vec U8) (b : Pairing × Bytes) : Prop := IsPairing a.1 b.1 ∧ bytes a.2.val = b.2
theorem kem_val : setup.KEM.val = 1568 := by simp [setup.KEM]
theorem joined_eq (l : List (alloc.vec.Vec U8)) : alloc.slice.joined core.clone.CloneU8
    (large_engine.alloc.vec.Vec.Insts.CoreBorrowBorrowSlice U8 Global) l = ok (l.flatMap (·.val)) := by
  have cl (s : Slice U8) : Slice.clone core.clone.CloneU8.clone s = ok s := by
    obtain ⟨s', e, g⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
    rw [e, g]
  induction l with
  | nil => rfl
  | cons x l ih => simp [alloc.slice.joined, ih, alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow, cl]; rfl
theorem owned_flat (l : List (alloc.vec.Vec U8)) : bytes (l.flatMap (·.val)) = (owned l).flatten := by
  simp [bytes, owned, List.flatMap_def, List.map_flatten, Function.comp_def]
theorem all_get {m : List Bytes} {p : Bytes → Prop} : (∀ x ∈ m, p x) ↔ ∀ j < m.length, p m[j]! := by
  rw [List.forall_mem_iff_forall_getElem]
  exact forall₂_congr fun j hj => by rw [getElem!_pos m j hj]
theorem differs_spec (kems : Messages) (good : Bool) (j : Usize) (hj : j.val < kems.val.length) :
    setup.Setup.new_loop0_loop0 ⟨0#usize, j⟩ kems good j
      ⦃ r => r = true ↔ good = true ∧ ∀ l < j.val, (owned kems.val)[l]! ≠ (owned kems.val)[j.val]! ⦄ := by
  unfold setup.Setup.new_loop0_loop0
  refine spec_mono (all_loop _ (fun l => (owned kems.val)[l]! ≠ (owned kems.val)[j.val]!) _ _ _ (by simp) ?_ ?_) fun r h => by simpa using h
  · intro l it it' x _ hl e
    simp only [setup.Setup.new_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    rw [vec_ne, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [owned_get _ hj, owned_get _ (hl.trans hj), ← hv, ← hw, Bool.and_eq_true, decide_eq_true_eq, Ne, Ne, bytes_inj,
      eq_comm (a := v.val)]
  · intro it it' x e
    simp [setup.Setup.new_loop0_loop0.body, e]

variable [W : Fact Words64]
theorem holders_spec (kems : Messages) (hn : kems.val.length < 2 ^ 32) :
    setup.holders kems ⦃ r => r.map (bytes ·.val) = holdersDigest (owned kems.val) ⦄ := by
  have big := umax
  unfold setup.holders holdersDigest
  dsimp only
  refine spec_bind (Pₘ := fun r => r = true ↔ ∀ k ∈ owned kems.val, k.length = 1568) ?_ fun g hg => ?_
  · unfold setup.holders_loop
    refine spec_mono (all_loop _ (fun l => (owned kems.val)[l]!.length = 1568) _ _ _ (by simp) ?_ ?_) fun r h => h.trans ?_
    · intro l it it' x _ hl e
      have hl : l.val < kems.val.length := by simpa using hl
      simp only [setup.holders_loop.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      refine ⟨_, rfl, ?_⟩
      rw [owned_get _ hl, ← hv, Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, kem_val, vec_len_val, bytes_length]
    · intro it it' x e
      simp [setup.holders_loop.body, e]
    · rw [all_get, owned_length]; simp
  split
  · have all := hg.1 ‹_›
    have l : (kems.val.flatMap (·.val)).length = 1568 * kems.val.length :=
      flat_length fun x hx => (bytes_length _).symm.trans (all _ (List.mem_map_of_mem hx))
    simp only [alloc.slice.Slice.concat, Slice.Insts.AllocSliceConcatTVec.concat, joined_eq, bind_tc_ok, lift]
    rw [dif_pos (by omega), bind_tc_ok]
    step with digest_spec "large-engine/holders" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨r, h⟩
    rw [if_pos all, Option.map_some, h, ← owned_flat]
    simp [joined, parts, Array.make]
  · rw [spec_ok, if_neg (mt hg.2 ‹_›)]; rfl
theorem gather_spec (n : Usize) (kems : Messages) (all : alloc.vec.Vec U8) (hn : n.val ≤ 256)
    (hl : kems.val.length = n.val) (hk : ∀ k ∈ kems.val, k.val.length < 2 ^ 32) (ha : all.val = []) :
    setup.Setup.new_loop0 ⟨0#usize, n⟩ kems all true ⦃ r good => bytes r.val = (owned kems.val).flatten ∧
      (good = true ↔ (owned kems.val).Nodup) ⦄ := by
  have big := umax
  have lm : (owned kems.val).length = n.val := by simpa [owned] using hl
  unfold setup.Setup.new_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Bool) => x.1.val.length ≤ k * 2 ^ 32 ∧
    bytes x.1.val = ((owned kems.val).take k).flatten ∧ (x.2 = true ↔ ∀ j < k, ∀ l < j, (owned kems.val)[l]! ≠ (owned kems.val)[j]!))
    _ _ _ _ (by simp) (by simp [ha]) ?_ ?_
  · rintro j it it' ⟨x, good⟩ hj e ⟨I0, I1, I2⟩
    dsimp only at I0 I1 I2
    have lj : j.val < kems.val.length := hl ▸ hj
    simp only [setup.Setup.new_loop0.body, e, bind_tc_ok]
    step with differs_spec kems _ j lj as ⟨g, hg⟩
    step as ⟨w, hw⟩
    have lw := hk w (hw ▸ List.getElem_mem _)
    have : j.val * 2 ^ 32 ≤ 256 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    step with extend_spec x (alloc.vec.Vec.deref w) (by simp only [deref_val]; omega) as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [hy, List.length_append, deref_val]; omega
    · rw [hy, bytes_append, I1, List.take_add_one, List.flatten_append, List.getElem?_eq_getElem (lm ▸ hj)]
      simp [hw, owned]
    · simp only [hg, I2, Nat.forall_lt_succ_right]
  · rintro it it' ⟨x, good⟩ e ⟨-, I1, I2⟩
    simp only [setup.Setup.new_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [I1, List.take_of_length_le lm.le], I2.trans ?_⟩
    generalize owned kems.val = M at *
    rw [List.Nodup, List.pairwise_iff_getElem, ← lm]
    exact ⟨fun h l j hl hj c => by simpa [hj, hl] using h j hj l c,
      fun h j hj l c => by simpa [hj, c.trans hj] using h l j (c.trans hj) hj c⟩

theorem new_spec [Ext] {κ : Kem} (K : Encapsulates κ) (t : Terms) (j : Usize) (kems : Messages) (d s : Digest)
    (ht : t.base.val < 2 ^ 63) (hk : ∀ k ∈ kems.val, k.val.length < 2 ^ 32) :
    setup.Setup.new t j kems d s ⦃ r => Matches Sends r (pairStart κ t j.val (owned kems.val) (bytes d.val) (bytes s.val)) ⦄ := by
  have big := umax; have kb := kem_val
  have lo := owned_length kems.val
  unfold setup.Setup.new pairStart setup.kem_key
  dsimp only
  step as ⟨b, hb⟩
  split
  swap; · rw [spec_ok, if_neg fun c => ‹¬ _› (hb.2 c.1)]; rfl
  have valid := hb.1 ‹_›
  have := valid.small
  step as ⟨b1, hb1⟩
  split
  swap; · rw [spec_ok, if_neg fun c => ‹¬ _› (hb1.2 c.2.1)]; rfl
  have whole := hb1.1 ‹_›
  split
  · rw [spec_ok, if_neg fun c => by have := c.2.2.1; scalar_tac]; rfl
  split
  · rw [spec_ok, if_neg fun c => by have := c.2.2.2.1; scalar_tac]; rfl
  have lk : kems.val.length = t.n.val := by scalar_tac
  have lj : j.val < kems.val.length := by scalar_tac
  step as ⟨v, hv⟩
  step with Encapsulates.key K as ⟨w, hw⟩
  rw [vec_ne, bind_tc_ok]
  have own : (owned kems.val)[j.val]! = κ.key (bytes d.val) ↔ v.val = w.val := by rw [owned_get _ lj, ← hv, ← hw, bytes_inj]
  split
  · rw [spec_ok, if_neg fun c => by have := own.1 c.2.2.2.2.1; simp_all]; rfl
  have own := own.2 (by simp_all)
  simp only [lift, bind_tc_ok]
  step with blank_array as ⟨z, hz⟩
  split
  · rw [spec_ok, if_neg fun c => c.2.2.2.2.2.1 (hz.1 ‹_›)]; rfl
  have full := mt hz.2 ‹_›
  step as ⟨c, hc⟩
  step with gather_spec t.n kems _ (by omega) lk hk (with_capacity_val c) as ⟨all, good, ha, hg⟩
  step with holders_spec kems (by omega) as ⟨o, ho⟩
  split
  swap; · rw [spec_ok, if_neg fun c => ‹¬ _› (hg.2 c.2.2.2.2.2.2.1)]; rfl
  have hg := hg.1 ‹_›
  unfold holdersDigest at ho
  rcases o with _ | a
  · rw [spec_ok, if_neg fun c => by rw [if_pos c.2.2.2.2.2.2.2] at ho; cases ho]; rfl
  have sized : ∀ k ∈ owned kems.val, k.length = 1568 := by by_contra c; rw [if_neg c] at ho; cases ho
  rw [if_pos sized, Option.map_some, Option.some_inj] at ho
  rw [if_pos ⟨valid, whole, by omega, by omega, own, full, hg, sized⟩]
  dsimp only
  step with digest_spec "large-engine/setup-salt" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨g, hg'⟩
  have eg : bytes g.val = digest "large-engine/setup-salt" (bytes s.val ++ bytes d.val) := by
    rw [hg']; simp [joined, parts, Array.make]
  simp only [ct.open, zeroize.Zeroizing.new, bind_tc_ok]
  step with zero_arrays as ⟨z, hz, lz⟩
  step with zero_arrays as ⟨z', hz', lz'⟩
  step as ⟨out, hout⟩
  have zs (v : alloc.vec.Vec (Array U8 32#usize)) (h : v.val = List.replicate t.n.val (Array.repeat 32#usize 0#u8)) :
      keyList v = (List.range t.n.val).map fun _ => zeros 32 := by
    rw [keyList, h, List.map_replicate, zero_bytes, List.map_const', List.length_range]; rfl
  exact ⟨⟨⟨⟨⟨valid, by dsimp only; omega, lz, .inl rfl, .inl whole⟩, whole⟩, ⟨rfl, rfl, zero_bytes _, ho⟩, zs z hz, rfl⟩, rfl,
    ⟨ha, lo.trans lk, sized⟩, ⟨rfl, rfl, eg⟩, zs z' hz'⟩, by simp [hout, eg]⟩

end Refine.LargeEngine.Proof.Setup
