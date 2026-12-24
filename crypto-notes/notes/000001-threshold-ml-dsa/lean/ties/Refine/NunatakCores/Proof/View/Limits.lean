import Refine.NunatakCores.Proof.View.Place
import Refine.NunatakCores.Proof.Profile.Chains
import Refine.NunatakCores.Proof.Values.Lanes
import Refine.Mldsa.Proof.Round
/-! # The constants of the tests -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
open Fips204 (R Rq ml65 real power2Round w1Encode toRq sampleInBall)
open Refine.Mldsa (vi vq rq si centre1 norm1 intProduct AllUnder AllRed used ballLoop)
variable {L : view.Limits} {p : Profile} {t : Vector Rq 6}

theorem core_val : profile.CORE.val = 1536 := by simp [profile.CORE]
theorem nonce_val : profile.NONCE.val = 1280 := by simp [profile.NONCE]
@[step] theorem holds_spec (L : view.Limits) (rule : U64) : view.Limits.holds L rule ⦃ r => r = true ⦄ := by simp [view.Limits.holds]
@[step] theorem top_bytes_spec : view.TOP_BYTES ⦃ r => r.val = 768 ⦄ := by
  have := core_val
  unfold view.TOP_BYTES
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega

theorem ones (i : ℕ) (hi : i < 1536) : bit (Array.repeat 24#usize core.num.U64.MAX).to_slice.val i = true := by
  have one (n i : ℕ) (h : i < n) : (List.replicate n core.num.U64.MAX)[i]! = core.num.U64.MAX := by simp [h]
  have : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax]
  rw [bit_eq, Array.val_to_slice, Array.repeat_val, one (24#usize : Usize).val _ (by simp; omega), this, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)
/-- The mask of the places of slot s in a core, stage by stage. -/
theorem mask_loop (W : Words64) (h : Row p) {s : ℕ} (hs : s < p.slots.val) (runs' : alloc.vec.Vec (Usize × Usize))
    (hr : pairs runs' = runs p (block p) s) (mask : alloc.vec.Vec U64) (hm : mask.val = List.replicate 24 0#u64) :
    view.Limits.new_loop1_loop0 ⟨0#usize, p.stages⟩ p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits p.masks p.slots
      p.approvers p.sealed runs' mask ⦃ r => r.val.length = 24 ∧ ∀ l < 1536, bit r.val l = decide (slotOf p (block p) (l % block p) = s) ⦄ := by
  obtain ⟨b1, -, b3, b4, b5, b6⟩ := h.block_eq
  have sp : spread (pairs runs') = inSlot p (block p) s := by rw [hr, h.spread_runs (.inr rfl) hs]
  have wi : Within (pairs runs') (block p) := hr ▸ h.within (.inr rfl) hs
  unfold view.Limits.new_loop1_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = 24 ∧
    ∀ l < 1536, bit r.val l = decide (l < k * block p ∧ slotOf p (block p) (l % block p) = s)) _ _ _ _ (by simp) ⟨by simp [hm], ?_⟩ ?_ ?_
  · intro l hl
    have one (n i : ℕ) (h : i < n) : (List.replicate n 0#u64)[i]! = 0#u64 := by simp [h]
    rw [bit_eq, hm, one _ _ (by omega)]; simp
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [view.Limits.new_loop1_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (block_spec h) fun n (hn : n.val = block p) => ?_
    have hkb : k.val * block p + block p ≤ 1536 := by rw [← Nat.succ_mul]; exact b1 ▸ Nat.mul_le_mul_right _ hk
    have : k.val * n.val ≤ 1536 := by rw [hn]; omega
    step as ⟨j, hj⟩
    rw [hn] at hj
    have hlen := inSlot_length p (block p) s
    have md (l : ℕ) (c1 : j.val ≤ l) (c2 : l - j.val < block p) : l % block p = l - j.val := by
      conv_lhs => rw [show l = (l - j.val) + k.val * block p by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c2]
    refine spec_bind (scatter_bits_spec W 24 24 r.slice j _ 0#usize 1#usize runs' (by simp) (by simp) (h1.trans (by simp)) (by simp) (by simp)
      (by rw [sp]; simp; omega) (fun x hx => by have := wi x hx; omega) (sp ▸ inSlot_nodup ..) ?_) fun y hy => ?_
    · intro c hc l hl
      rw [sp, mem_inSlot] at hl
      have : c = 0 := by simpa using hc
      subst this
      simp only [plane, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
      exact (h2 _ (by omega)).trans (decide_eq_false fun u => by omega)
    · refine ⟨_, rfl, hy.1.trans h1, fun l hl => ?_⟩
      have := hy.2 0 (by simp) l (by omega)
      simp only [plane, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, sp, mem_inSlot] at this
      show bit y.val l = _
      rw [this, Nat.succ_mul]
      split
      · rename_i c
        obtain ⟨c1, c2, c3⟩ := c
        have hi : (inSlot p (block p) s).idxOf (l - j.val) < 1536 :=
          (List.idxOf_lt_length_of_mem (mem_inSlot.2 ⟨c2, c3⟩)).trans_le (by omega)
        exact (ones _ (by simpa using hi)).trans (decide_eq_true ⟨by omega, md l c1 c2 ▸ c3⟩).symm
      · rename_i c
        refine (h2 l hl).trans (decide_eq_decide.2 ⟨fun ⟨u, v⟩ => ⟨by omega, v⟩, fun ⟨u, v⟩ => ⟨?_, v⟩⟩)
        by_contra g
        exact c ⟨by omega, by omega, md l (by omega) (by omega) ▸ v⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [view.Limits.new_loop1_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, fun l hl => (h2 l hl).trans (by simp [b1, hl])⟩

@[step] theorem limits_spec (W : Words64) (g : key.Group) (h : Row g.profile) (ht : AllRed g.t.val 6) :
    view.Limits.new g ⦃ L => IsLimits L g.profile (vq g.t.val 6) ⦄ := by
  have hs := h.slots_le
  have hf := h.f_le
  have := @usize_big
  unfold view.Limits.new view.Limits.new_loop0
  refine spec_bind (index_loop _ (fun k (x : Array (Array I32 256#usize) 6#usize) => ∀ i < k,
    si x.val[i]! = (rq g.t.val[i]!).map fun x => (power2Round x).2) (fun y => y.1 = g ∧ ∀ i < 6,
    si y.2.val[i]! = (rq g.t.val[i]!).map fun x => (power2Round x).2) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [view.Limits.new_loop0.body, e, bind_tc_ok]
    refine spec_bind (Mldsa.read_spec g.t i hi) fun a ha => spec_bind (Mldsa.power2rounds_spec a (ha ▸ ht.2 _ hi)) fun ⟨b, c⟩ hc => ?_
    step as ⟨y, hy⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hy, Mldsa.set_get x i c j hi]
    split
    · subst j; rw [← ha]; exact hc.2.2.2
    · exact hx j (by omega)
  · intro it it' x e hx
    simp only [view.Limits.new_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, rfl, hx⟩
  rintro ⟨g', t0⟩ ⟨rfl, h0⟩
  dsimp only at h0 ⊢
  unfold view.Limits.new_loop1
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec U64)) => x.val.length = k ∧
    ∀ s (h : s < x.val.length), pairs x.val[s].1 = runs g'.profile (block g'.profile) s ∧ x.val[s].2.val.length = 24 ∧
      ∀ l < 1536, bit x.val[s].2.val l = decide (slotOf g'.profile (block g'.profile) (l % block g'.profile) = s))
    (fun x => x.val.length = g'.profile.slots.val ∧
    ∀ s (h : s < x.val.length), pairs x.val[s].1 = runs g'.profile (block g'.profile) s ∧ x.val[s].2.val.length = 24 ∧
      ∀ l < 1536, bit x.val[s].2.val l = decide (slotOf g'.profile (block g'.profile) (l % block g'.profile) = s))
    _ _ _ (by simp) (by simp) ?_ ?_) fun slots hslots => ?_
  · rintro s it it' x hi e ⟨h1, h2⟩
    simp only [view.Limits.new_loop1.body, e, bind_tc_ok]
    refine spec_bind (block_spec h) fun n hn => spec_bind (runs_spec W n s h (.inr hn) hi) fun r hr => ?_
    have := core_val
    step as ⟨w, hw⟩
    step as ⟨mask, hm⟩
    refine spec_bind (mask_loop W h hi r (hn ▸ hr) mask (by rw [hm, show w.val = 24 by omega])) fun m hm' => ?_
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, h1], fun j hj => ?_⟩
    simp only [hy, List.length_append, List.length_singleton] at hj
    simp only [hy]
    by_cases c : j < x.val.length
    · rw [List.getElem_append_left c]; exact h2 j c
    · have : j = s.val := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]
      exact this ▸ ⟨hn ▸ hr, hm'⟩
  · rintro it it' x e hx
    simp only [view.Limits.new_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩
  refine spec_bind (places_spec W h) fun ⟨a, b⟩ hab => ?_
  simp only [spec_ok]
  exact ⟨rfl, hab.1, hab.2, fun i => by rw [h0 i i.isLt, ← Mldsa.vq_getElem _ 6 i i.isLt]; rfl, hslots.1, hslots.2, rfl⟩

@[step] theorem reply_bytes_spec (W : Words64) (step : Usize) (h : Row p) (hL : IsLimits L p t) :
    view.Limits.reply_bytes L step ⦃ r => r.val = replyBytes p step.val ⦄ := by
  obtain ⟨-, ⟨c, b2⟩, b3, b4, -⟩ := h.block_eq
  have := nonce_val
  unfold view.Limits.reply_bytes
  rw [hL.profile]
  split
  · rw [replyBytes, if_pos (by scalar_tac)]; exact top_bytes_spec
  · split
    · rw [replyBytes, if_neg (by scalar_tac), if_pos (by scalar_tac)]
      refine spec_bind (block_spec h) fun n hn => spec_mono (bytes_spec W n _ (by omega) (by simp)) fun r hr => ?_
      simp at hr; omega
    · rw [replyBytes, if_neg (by scalar_tac), if_neg (by scalar_tac)]
      refine spec_mono (bytes_spec W _ _ (by omega) (by simp)) fun r hr => ?_
      simp at hr; omega
theorem replyBytes_le (h : Row p) (step : ℕ) : 736 ≤ replyBytes p step ∧ replyBytes p step ≤ 4416 := by
  obtain ⟨-, -, b3, b4, -⟩ := h.block_eq
  unfold replyBytes
  split_ifs <;> omega
theorem release_le (h : Row p) : (releaseBits p).getD 23 ≤ 23 := by
  have := h.release.1
  cases e : releaseBits p with
  | none => simp
  | some b => have := this b e; simp; omega
theorem sentBytes_le (h : Row p) (step : ℕ) : replyBytes p step ≤ 4416 ∧ sentBytes p step ≤ 4416 := by
  have := replyBytes_le h step
  have := release_le h
  have := h.f_le
  unfold sentBytes
  split_ifs <;> omega
/-- The width of the release, with 23 bits for residues. -/
theorem unwrap_bits {o : Option Usize} (e : o.map (·.val) = releaseBits p) :
    (core.option.Option.unwrap_or o 23#usize).val = (releaseBits p).getD 23 := by
  rw [← e]; cases o <;> simp [core.option.Option.unwrap_or]
@[step] theorem sent_bytes_spec (W : Words64) (step : Usize) (h : Row p) (hL : IsLimits L p t) :
    view.Limits.sent_bytes L step ⦃ r => r.val = sentBytes p step.val ⦄ := by
  obtain ⟨-, -, -, -, b5, b6⟩ := h.block_eq
  have := nonce_val
  have := h.f_le
  have := release_le h
  have := @usize_big
  unfold view.Limits.sent_bytes sentBytes
  rw [hL.profile]
  split
  · rw [if_pos (by scalar_tac)]; exact reply_bytes_spec W step h hL
  · rw [if_neg (by scalar_tac)]
    step as ⟨i, hi⟩
    split
    · rw [if_pos (by scalar_tac)]
      refine spec_bind (reply_bytes_spec W step h hL) fun a ha => ?_
      rw [replyBytes, if_neg (by scalar_tac), if_neg (by scalar_tac)] at ha
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      omega
    · rw [if_neg (by scalar_tac)]
      refine spec_bind (release_bits_spec W h) fun o ho => ?_
      simp only [lift, bind_tc_ok]
      have := unwrap_bits ho
      refine spec_mono (bytes_spec W _ _ (by omega) (by omega)) fun r hr => ?_
      rw [nonce_val] at hr
      omega
theorem range_at {v : alloc.vec.Vec profile.Range} {n : ℕ} {f : ℕ → Ranges} (e : v.val.map ranges = (List.range n).map f) (l : Usize) (hl : l.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice profile.Range) v l ⦃ r => ranges r = f l.val ⦄ := by
  have hn : v.val.length = n := by simpa using congrArg List.length e
  step as ⟨r, hr⟩
  have := List.getElem_of_eq e (i := l.val) (by simpa [hn] using hl)
  simpa [hr] using this
@[step] theorem at_core_spec (l : Usize) (hL : IsLimits L p t) (hl : l.val < 1536) : view.Limits.at_core L l ⦃ r => ranges r = atCore p l.val ⦄ :=
  range_at hL.core l hl
@[step] theorem at_nonce_spec (l : Usize) (hL : IsLimits L p t) (hl : l.val < 1280) : view.Limits.at_nonce L l ⦃ r => ranges r = atNonce p l.val ⦄ :=
  range_at hL.nonce l hl

end Refine.NunatakCores.Proof
