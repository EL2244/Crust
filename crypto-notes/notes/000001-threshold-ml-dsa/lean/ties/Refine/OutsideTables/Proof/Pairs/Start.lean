import Refine.OutsideTables.Proof.Pairs.Stored
/-! # The first step of a run for pair keys -/
noncomputable section
namespace Refine.OutsideTables.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.pairs (Pairing)
open Refine.SeedEngine.Proof.Setup
set_option linter.unusedSimpArgs false

theorem bytes_val : pairs.BYTES.val = 1568 := by simp [pairs.BYTES]
theorem differs_spec (kems : Slice (alloc.vec.Vec U8)) (good : Bool) (j : Usize) (hj : j.val < kems.val.length) :
    Pairing.new_loop0_loop0 ⟨0#usize, j⟩ kems good j
      ⦃ r => r = true ↔ good = true ∧ ∀ l < j.val, (owned kems.val)[l]! ≠ (owned kems.val)[j.val]! ⦄ :=
  Setup.differs_spec kems good j hj
theorem gather_spec (W : Words64) (n : Usize) (kems : Slice (alloc.vec.Vec U8)) (all : alloc.vec.Vec U8) (hn : n.val ≤ 89)
    (hl : kems.val.length = n.val) (hk : ∀ k ∈ kems.val, k.val.length < 2 ^ 32) (ha : all.val = []) :
    Pairing.new_loop0 ⟨0#usize, n⟩ kems all true ⦃ r good => bytes r.val = (owned kems.val).flatten ∧
      (good = true ↔ (∀ k ∈ owned kems.val, k.length = 1568) ∧ (owned kems.val).Nodup) ⦄ := by
  have big := umax W
  have lm : (owned kems.val).length = n.val := by simpa [owned] using hl
  unfold Pairing.new_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Bool) => x.1.val.length ≤ k * 2 ^ 32 ∧
    bytes x.1.val = ((owned kems.val).take k).flatten ∧ (x.2 = true ↔ ∀ j < k, (owned kems.val)[j]!.length = 1568 ∧
      ∀ l < j, (owned kems.val)[l]! ≠ (owned kems.val)[j]!)) _ _ _ _ (by simp) (by simp [ha]) ?_ ?_
  · rintro j it it' ⟨x, good⟩ hj e ⟨I0, I1, I2⟩
    dsimp only at I0 I1 I2
    have lj : j.val < kems.val.length := hl ▸ hj
    simp only [Pairing.new_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step with differs_spec kems _ j lj as ⟨g, hg⟩
    step as ⟨w, hw⟩
    have lw := hk w (hw ▸ List.getElem_mem _)
    have : j.val * 2 ^ 32 ≤ 89 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    step with extend_spec x (alloc.vec.Vec.deref w) (by simp only [deref_val]; omega) as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [hy, List.length_append, deref_val]; omega
    · rw [hy, bytes_append, I1, List.take_add_one, List.flatten_append, List.getElem?_eq_getElem (lm ▸ hj)]
      simp [hw, owned]
    · simp only [hg, Bool.and_eq_true, I2, Nat.forall_lt_succ_right, decide_eq_true_eq, Setup.owned_at _ lj, ← hv, bytes_length, and_assoc,
        UScalar.eq_equiv, vec_len_val, bytes_val]
  · rintro it it' ⟨x, good⟩ e ⟨-, I1, I2⟩
    simp only [Pairing.new_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [I1, List.take_of_length_le lm.le], I2.trans ?_⟩
    generalize owned kems.val = M at *
    rw [List.Nodup, List.pairwise_iff_getElem, ← lm, List.forall_mem_iff_forall_getElem]
    exact ⟨fun h => ⟨fun j hj => by simpa [hj] using (h j hj).1, fun l j hl hj c => by simpa [hj, hl] using (h j hj).2 l c⟩,
      fun h j hj => ⟨by simpa [hj] using h.1 j hj, fun l c => by simpa [hj, c.trans hj] using h.2 l j (c.trans hj) hj c⟩⟩
theorem apart_spec (setup kems : Slice (alloc.vec.Vec U8)) : pairs.apart setup kems ⦃ r =>
    r = true ↔ (owned setup.val).Nodup ∧ ∀ a ∈ owned kems.val, ∀ b ∈ owned setup.val, a ≠ b ⦄ := by
  have ls : (owned setup.val).length = setup.val.length := by simp [owned]
  have lk : (owned kems.val).length = kems.val.length := by simp [owned]
  unfold pairs.apart pairs.apart_loop0
  refine spec_mono (all_loop _ (fun j => (∀ l < j, (owned setup.val)[l]! ≠ (owned setup.val)[j]!) ∧
    ∀ l < kems.val.length, (owned setup.val)[j]! ≠ (owned kems.val)[l]!) _ _ _ (by simp) ?_ ?_) fun r h => h.trans ?_
  · intro j it it' x _ hj e
    have hj : j.val < setup.val.length := by simpa using hj
    simp only [pairs.apart_loop0.body, e, bind_tc_ok]
    refine spec_bind (show pairs.apart_loop0_loop0 ⟨0#usize, j⟩ setup x j ⦃ _ ⦄ from Setup.differs_spec setup x j hj) fun y hy => ?_
    unfold pairs.apart_loop0_loop1
    refine spec_bind (all_loop _ (fun l => (owned setup.val)[j.val]! ≠ (owned kems.val)[l]!) _ _ _ (by simp) ?_ ?_) fun z hz =>
      (spec_ok _).2 ⟨_, rfl, by rw [hz, hy, and_assoc]; simp⟩
    · intro l it it' x _ hl e
      have hl : l.val < kems.val.length := by simpa using hl
      simp only [pairs.apart_loop0_loop1.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      rw [vec_ne, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [Setup.owned_at _ hj, Setup.owned_at _ hl, ← hv, ← hw, Bool.and_eq_true, decide_eq_true_eq, Ne, Ne, bytes_inj]
    · intro it it' x e
      simp [pairs.apart_loop0_loop1.body, e]
  · intro it it' x e
    simp [pairs.apart_loop0.body, e]
  · rw [show (Slice.len setup).val = (owned setup.val).length by simp [ls], ← lk]
    generalize owned setup.val = M, owned kems.val = L
    rw [List.Nodup, List.pairwise_iff_getElem]
    simp only [List.forall_mem_iff_forall_getElem]
    exact ⟨fun ⟨_, h⟩ => ⟨fun l j hl hj c => by simpa [hj, hl] using (h j (by simp) hj).1 l c,
        fun l hl j hj => by simpa [hj, hl, eq_comm] using (h j (by simp) hj).2 l hl⟩,
      fun h => ⟨trivial, fun j _ hj => ⟨fun l c => by simpa [hj, c.trans hj] using h.1 l j (c.trans hj) hj c,
        fun l hl => by simpa [hj, hl, eq_comm] using h.2 l hl j hj⟩⟩⟩
theorem zero64 : bytes (Array.repeat 64#usize 0#u8).val = zeros 64 := by simp [bytes, zeros]; rfl
theorem zero32 : bytes (Array.repeat 32#usize 0#u8).val = zeros 32 := by simp [bytes, zeros]; rfl

theorem new_spec [Ext] {κ : Kem} (K : Encapsulates κ) (W : Words64) (p) (j : Usize) (kems setup : Slice (alloc.vec.Vec U8)) (d s : Digest)
    (hp : parties p < 2 ^ 64) (hk : ∀ k ∈ kems.val ++ setup.val, k.val.length < 2 ^ 32) :
    Pairing.new p j (kems, setup) d s ⦃ r => Matches Sends r (pairing κ p j.val (owned kems.val) (owned setup.val) (bytes d.val) (bytes s.val)) ⦄ := by
  have big := umax W; have kb := bytes_val
  obtain ⟨hk, hs⟩ := List.forall_mem_append.1 hk
  have ls : (owned setup.val).length = setup.val.length := by simp [owned]
  have lo : (owned kems.val).length = kems.val.length := by simp [owned]
  unfold Pairing.new pairing
  dsimp only
  refine spec_bind (show Profile.parties p ⦃ r => r.val = parties p ⦄ by unfold Profile.parties parties at *; step*) fun n hn => ?_
  step with valid_spec W as ⟨b, hb⟩
  split
  swap; · rw [spec_ok, if_neg fun c => ‹¬ _› (hb.2 c.1)]; rfl
  have row := hb.1 ‹_›
  have := sizes row
  split
  · rw [spec_ok, if_neg fun c => by have := c.2.1; scalar_tac]; rfl
  split
  · rw [spec_ok, if_neg fun c => by have := c.2.2.1; scalar_tac]; rfl
  have lk : kems.val.length = n.val := by scalar_tac
  have lj : j.val < kems.val.length := by scalar_tac
  step as ⟨v, hv⟩
  step with Encapsulates.key K as ⟨w, hw⟩
  rw [vec_ne, bind_tc_ok]
  have own : (owned kems.val)[j.val]! = κ.key (bytes d.val) ↔ v.val = w.val := by rw [Setup.owned_at _ lj, ← hv, ← hw, bytes_inj]
  split
  · rw [spec_ok, if_neg fun c => by have := own.1 c.2.2.2.1; simp_all]; rfl
  have own := own.2 (by simp_all)
  step as ⟨c, hc⟩
  step with gather_spec W n kems _ (by omega) lk hk (with_capacity_val c) as ⟨all, good, ha, hg⟩
  split
  swap; · rw [spec_ok, if_neg fun c => ‹¬ _› (hg.2 ⟨(List.forall_mem_append.1 c.2.2.2.2.2.1).1, (List.nodup_append.1 c.2.2.2.2.2.2).1⟩)]; rfl
  have hg := hg.1 ‹_›
  split
  · rw [spec_ok, if_neg fun c => by have := c.2.2.2.2.1; scalar_tac]; rfl
  have lm : setup.val.length = p.m.val := by scalar_tac
  step with apart_spec setup kems as ⟨q, hq⟩
  split
  swap; · rw [spec_ok, if_neg fun c => ‹¬ _› (hq.2 (List.nodup_append.1 c.2.2.2.2.2.2).2)]; rfl
  have hq := hq.1 ‹_›
  step with holders_spec W setup (by omega) hs as ⟨o, ho⟩
  split at ho
  swap
  · obtain rfl := Option.map_eq_none_iff.1 ho
    rw [spec_ok, if_neg fun c => ‹¬ _› (List.forall_mem_append.1 c.2.2.2.2.2.1).2]; rfl
  obtain ⟨hd, rfl, ea⟩ := Option.map_eq_some_iff.1 ho
  rw [if_pos ⟨row, by omega, by omega, own, by omega, List.forall_mem_append.2 ⟨hg.1, ‹_›⟩, List.nodup_append.2 ⟨hg.2, hq⟩⟩, ← ea]
  dsimp only
  step with lists_spec W as ⟨l, hl⟩
  rw [deref_val, ha] at hl
  simp only [lift, bind_tc_ok]
  step with digest_spec "frazil-outside/pairs-salt" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨g, hg'⟩
  have eg : bytes g.val = pairSalt (bytes s.val) (listsOf p (bytes hd.val) (owned kems.val).flatten) j.val := by
    rw [hg', pairSalt, ← hl, ← byte_cast]; simp [joined, parts, Array.make]
  simp only [ct.open, zeroize.Zeroizing.new, bind_tc_ok]
  step with Store.zero_keys as ⟨z, hz, lz⟩
  step as ⟨out, hout⟩
  refine ⟨⟨⟨⟨row, by dsimp only; omega, lz.trans hn⟩, ⟨rfl, rfl, rfl, hl, zero64⟩, ?_⟩, rfl, ⟨ha, by dsimp only; omega, hg.1⟩, rfl, rfl, eg⟩, ?_⟩
  · simp [keyList, hz, hn]; exact .inr rfl
  · simp [hout, eg]

end Refine.OutsideTables.Proof.Pairs
