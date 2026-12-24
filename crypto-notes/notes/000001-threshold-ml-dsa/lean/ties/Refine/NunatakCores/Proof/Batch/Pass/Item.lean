import Refine.NunatakCores.Proof.Batch.Pass.Kept
/-! # A new item -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {sh : key.Share} {b : batch.Batch} {y : State}

/-- A copy of run number k of n values. -/
theorem copy_chunk {T β : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) (a z : Usize) {n k : ℕ}
    (ha : a.val = n * k) (hz : z.val = n * k + n) (hl : n * k + n ≤ v.val.length) {f : alloc.vec.Vec T → Result β} {post : β → Prop}
    (hf : ∀ w : alloc.vec.Vec T, w.val = chunk v.val n k → f w ⦃ post ⦄) :
    (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, z⟩
        let w ← alloc.slice.Slice.to_vec inst s
        f w) ⦃ post ⦄ := by
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, z⟩ v.slice (by scalar_tac) (hz ▸ hl)) fun s hs => ?_
  refine spec_bind (SeedEngine.Batch.Proof.toVec_spec inst hc s) fun w hw => hf w ?_
  rw [hw, hs.1, List.slice, ha, hz, chunk, Nat.add_sub_cancel_left]; rfl
/-- The same for attempt k, as the last call or with more to follow. -/
theorem last_run {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) (c k : Usize) {n : ℕ}
    (hn : c.val = n) (h1 : n ≤ 1536) (hk : k.val < 64) (hl : (k.val + 1) * n ≤ v.val.length) :
    (do let a ← c * k
        let i ← k + 1#usize
        let z ← c * i
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, z⟩
        alloc.slice.Slice.to_vec inst s) ⦃ w => w.val = chunk v.val n k.val ⦄ := by
  subst hn
  have : c.val * (k.val + 1) ≤ 1536 * 64 := Nat.mul_le_mul h1 hk
  have e : c.val * (k.val + 1) = c.val * k.val + c.val := Nat.mul_succ ..
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨z, hz⟩
  rw [hi] at hz
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, z⟩ v.slice (by scalar_tac)
    (show z.val ≤ v.val.length by rw [hz, Nat.mul_comm]; exact hl)) fun s hs => ?_
  refine spec_mono (SeedEngine.Batch.Proof.toVec_spec inst hc s) fun w hw => ?_
  rw [hw, hs.1, List.slice, ha, hz, e, chunk, Nat.add_sub_cancel_left]; rfl
theorem copy_run {T β : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) (c k : Usize) {n : ℕ}
    (hn : c.val = n) (h1 : n ≤ 1536) (hk : k.val < 64) (hl : (k.val + 1) * n ≤ v.val.length) {f : alloc.vec.Vec T → Result β} {post : β → Prop}
    (hf : ∀ w : alloc.vec.Vec T, w.val = chunk v.val n k.val → f w ⦃ post ⦄) :
    (do let a ← c * k
        let i ← k + 1#usize
        let z ← c * i
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, z⟩
        let w ← alloc.slice.Slice.to_vec inst s
        f w) ⦃ post ⦄ := by
  have := spec_bind (last_run inst hc v c k hn h1 hk hl) hf
  simpa only [bind_assoc] using this
theorem chunk_map {α β : Type} (f : α → β) (l : List α) (n k : ℕ) : (chunk l n k).map f = chunk (l.map f) n k := by
  simp [chunk, List.map_take, List.map_drop]
theorem chunk_mem {α : Type} {l : List α} {n k : ℕ} {a : α} (h : a ∈ chunk l n k) : a ∈ l := List.mem_of_mem_drop (List.mem_of_mem_take h)
theorem chunk_length {α : Type} {l : List α} {n k : ℕ} (h : n * k + n ≤ l.length) : (chunk l n k).length = n := by simp [chunk]; omega
theorem HoldsQ.chunk {v : List U32} {l : List Fq} (h : HoldsQ v l) (n k : ℕ) : HoldsQ (chunk v n k) (chunk l n k) :=
  ⟨fun a ha => h.1 a (chunk_mem ha), by rw [chunk_map, h.2]⟩
theorem nats_chunk {ty} (v : List (UScalar ty)) (n k : ℕ) : nats (chunk v n k) = chunk (nats v) n k := chunk_map ..
/-- The number of a new item lies under the count of the new items of its side. -/
theorem new_lt {p o A l P} (h : Lays p o A l P) {k i : ℕ} {a : Usize} (hk : k < attempts o) (hi : i ≤ p.stages.val)
    (ha : ((origins o)[k]!)[i]! = .New a) : a.val < tally o (min i 1) false := by
  obtain ⟨f1, -, -, f2⟩ := h.from_length
  have e : origins o = l.from.val.map (·.val) := h.from.symm
  have lk : k < (origins o).length := by rw [e, List.length_map]; omega
  have m : (origins o)[k]! ∈ origins o := by rw [getElem!_pos (origins o) k lk]; exact List.getElem_mem lk
  have len : ((origins o)[k]!).length = 1 + p.stages.val := by
    obtain ⟨v, hv, e'⟩ := List.mem_map.1 (e ▸ m : (origins o)[k]! ∈ l.from.val.map (·.val))
    rw [← e', f2 v hv]
  refine (h.side (show min i 1 < 2 by omega)).2.2.2.2.1 a (List.mem_flatMap.2 ⟨_, m, ?_⟩)
  rw [← ha]
  generalize (origins o)[k]! = u at len ⊢
  rw [getElem!_pos u i (by omega)]
  split
  · exact List.mem_iff_getElem.2 ⟨0, by simp; omega, by simp; congr 1; omega⟩
  · exact List.mem_iff_getElem.2 ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩

theorem item_spec (W : Words64) (h : Prepares sh b y) (k i a : Usize) (hk : k.val < attempts y.order) (hi : i.val ≤ sh.group.profile.stages.val)
    (ha : ((origins y.order)[k.val]!)[i.val]! = .New a) {v : Item} (e : item sh.group.profile y k.val i.val a.val = .ok v) :
    batch.Batch.item b sh.group.profile k i a ⦃ z => IsItem (deg sh.group.profile) z v ⦄ := by
  have lays := h.layout.2
  have row := lays.row
  have bl := row.block_eq
  have fl := lays.from_length
  have lt := new_lt lays hk hi ha
  have N := nonce_val
  have C := core_val
  simp only [item, bind_ok, pure_ok] at e
  obtain ⟨bits, eb, rfl⟩ := e
  unfold batch.Batch.item
  refine spec_bind (rid_spec (h.live W)) fun rid hrid => ?_
  rw [h.layout.1]
  by_cases g : 0 < i.val
  · rw [if_pos (by scalar_tac), if_pos g]
    rw [if_pos g, show min i.val 1 = (1#usize).val by simp; omega] at eb
    rw [show min i.val 1 = (1#usize).val by simp; omega] at lt
    refine spec_bind (block_spec row) fun n hn => spec_bind (zeroize.Zeroizing.deref_spec _ _) fun c hc => ?_
    have b1 : block sh.group.profile * i.val ≤ 1536 := by nlinarith
    have b2 : block sh.group.profile * (i.val - 1) + block sh.group.profile = block sh.group.profile * i.val := by
      rw [← Nat.mul_succ]; congr 1; omega
    have b3 : block sh.group.profile * (sh.group.profile.stages.val * k.val + (i.val - 1)) = 1536 * k.val + block sh.group.profile * (i.val - 1) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ sh.group.profile.stages.val, bl.1]
    step as ⟨j0, h0⟩
    step as ⟨j1, h1⟩
    step as ⟨j2, h2⟩
    rw [C] at h0
    rw [hn, h1] at h2
    step as ⟨j3, h3⟩
    step as ⟨j4, h4⟩
    step as ⟨j5, h5⟩
    rw [C] at h4
    rw [hn] at h5
    step as ⟨j6, h6⟩
    have lc := h.core.1.length
    refine copy_chunk (n := block sh.group.profile) (k := sh.group.profile.stages.val * k.val + (i.val - 1)) _ (fun _ => rfl) c j3 j6
      (by omega) (by omega) (by rw [hc, lc, h.core.2]; omega) fun w hw => ?_
    refine spec_bind (kept_spec (h.live W) lays 1#usize a n (by simp) (by simpa [size] using hn) lt (by simpa using eb)) fun z hz => ?_
    exact (spec_ok _).2 ⟨hrid, congrArg _ lays.roles.2.1, rfl, rfl, by rw [hw, hc]; exact h.core.1.chunk .., hz.1, rfl, rfl⟩
  · have i0 : i.val = 0 := by omega
    rw [if_neg (by scalar_tac), if_neg g]
    rw [if_neg g, show min i.val 1 = (0#usize).val by simp; omega] at eb
    rw [show min i.val 1 = (0#usize).val by simp; omega] at lt
    refine spec_bind (zeroize.Zeroizing.deref_spec _ _) fun c hc => ?_
    refine copy_run _ (fun _ => rfl) c _ k N (by omega) (by omega) (by rw [hc, h.nonce.1.length, h.nonce.2]; omega) fun w hw => ?_
    have lg : b.g.val.length = attempts y.order * 1280 := by rw [← h.g.2.1, ← h.g.1, nats, List.length_map]
    have lo : b.own.val.val.length = attempts y.order * 1280 := by rw [← h.own.2, ← h.own.1, nats, List.length_map]
    refine copy_run _ (fun _ => rfl) b.g _ k N (by omega) (by omega) (by omega) fun gg hg => ?_
    refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => nats o.val = if y.rank.isSome then chunk y.own 1280 k.val else []) ?_ fun o ho => ?_
    · rw [← h.rank.1, Option.isSome_map]
      cases b.rank with
      | none => simp [nats]
      | some j =>
        simp only [Option.isSome_some, if_true]
        refine spec_bind (zeroize.Zeroizing.deref_spec _ _) fun c hc => ?_
        exact spec_mono (last_run _ (fun _ => rfl) c _ k N (by omega) (by omega) (by rw [hc]; omega)) fun w hw => by
          rw [hw, hc, nats_chunk, h.own.1]
    rw [formEq_eq, bind_tc_ok]
    have pts : HoldsQ w.val (chunk y.nonce 1280 k.val) := by rw [hw, hc]; exact h.nonce.1.chunk ..
    have eg : nats gg.val = chunk y.g 1280 k.val := by rw [hg, nats_chunk, h.g.1]
    by_cases f : sh.group.profile.form = .Exact
    · rw [if_pos (by simpa using f)]
      rw [if_pos f] at eb
      refine spec_bind (kept_spec (h.live W) lays 0#usize a _ (by simp) (by simpa [size] using N) lt (by simpa using eb)) fun z hz => ?_
      exact (spec_ok _).2 ⟨hrid, congrArg _ lays.roles.2.1, rfl, i0, pts, hz.1, eg, ho⟩
    · rw [if_neg (by simpa using f)]
      rw [if_neg f] at eb
      cases eb
      exact (spec_ok _).2 ⟨hrid, congrArg _ lays.roles.2.1, rfl, i0, pts, .nil, eg, ho⟩

end Refine.NunatakCores.Prep
