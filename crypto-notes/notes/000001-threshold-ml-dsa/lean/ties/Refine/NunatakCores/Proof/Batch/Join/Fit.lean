import Refine.NunatakCores.Proof.Batch.Join.Order
/-! # The tests on carried items -/
noncomputable section
namespace Refine.NunatakCores.Prep.Join
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)

theorem fits_spec (x : items.Item) (part places vectors m : Usize) (rank : Option Usize) (hm : m.val ≤ 8) (hp : places.val ≤ 1536) :
    batch.fits x part places vectors m rank ⦃ r => (r = true ↔ x.part.val = part.val ∧ x.points.val.length = places.val ∧
      x.bits.val.length = vectors.val ∧ (∀ v ∈ x.bits.val, v.val.length = m.val * places.val / 64) ∧
      (part.val = 0 → x.g.val.length = 1280 ∧ x.own.val.length = if rank.isSome then 1280 else 0)) ⦄ := by
  have b : m.val * places.val ≤ 8 * 1536 := Nat.mul_le_mul hm hp
  have loop : ∀ good, batch.fits_loop ⟨0#usize, x.bits.len⟩ x.bits places m good ⦃ r =>
      (r = true ↔ good = true ∧ ∀ v ∈ x.bits.val, v.val.length = m.val * places.val / 64) ⦄ := by
    intro good
    unfold batch.fits_loop
    refine spec_mono (all_loop _ (fun i => ∀ h : i < x.bits.val.length, x.bits.val[i].val.length = m.val * places.val / 64) _ _ _ (by simp)
      ?_ ?_) fun r h => ?_
    · intro i it it' g _ hi e
      have hi' : i.val < x.bits.val.length := by simpa using hi
      simp only [batch.fits_loop.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, vec_len_val, hc, ha, hv, hi', forall_true_left]
    · intro it it' g e
      simp [batch.fits_loop.body, e]
    · rw [h, vec_len_val, List.forall_mem_iff_forall_getElem]
      exact and_congr_right fun _ => ⟨fun a i hi => a i (by simp) hi hi, fun a i _ _ hi => a i hi⟩
  unfold batch.fits
  refine spec_bind (Pₘ := fun g => g = true ↔ x.part.val = part.val ∧ x.points.val.length = places.val ∧ x.bits.val.length = vectors.val)
    (by dsimp only; split_ifs with a c <;> simp_all [UScalar.eq_equiv]) fun good hg => ?_
  refine spec_bind (loop good) fun g1 h1 => ?_
  have N : profile.NONCE.val = 1280 := by simp [profile.NONCE]
  rw [hg] at h1
  clear loop hg
  dsimp only
  by_cases z : part.val = 0
  · have z' : ¬ part > 0#usize := fun c => by have : 0 < part.val := c; omega
    cases rank <;> split_ifs <;> simp_all [UScalar.eq_equiv, core.option.Option.is_some, and_assoc]
  · have z' : part > 0#usize := show 0 < part.val by omega
    split_ifs <;> simp_all [and_assoc]

/-- The carried items, in the order of the places. -/
def heldAt (held : Slice pool.Held) (places : Slice Usize) : List items.Item := places.val.filterMap fun i => held.val[i.val]?.map (·.item)
theorem heldAt_get {held : Slice pool.Held} {places : Slice Usize} (hp : ∀ i ∈ places.val, i.val < held.val.length) :
    (heldAt held places).length = places.val.length ∧
      ∀ a (h : a < places.val.length), (heldAt held places)[a]? = some (held.val[places.val[a].val]'(hp _ (List.getElem_mem h))).item := by
  unfold heldAt
  generalize places.val = l at hp ⊢
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hp j (by simp [hj])
    rw [List.filterMap_cons, List.getElem?_eq_getElem (hp i (by simp))]
    refine ⟨by simp [h1], fun a h => ?_⟩
    cases a with
    | zero => rfl
    | succ a => exact h2 a (by simpa using h)

variable {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan}
/-- The carried item at part number i has a place and its form. -/
def Fitting (p : Profile) (o : items.Order) (l : Layout) (H : List items.Item) (signs : Bool) (i : ℕ) : Prop :=
  let part := i % (1 + p.stages.val)
  (nameAt o (1 + p.stages.val) i).isSome → ∃ y, H[seenAll o i]? = some y ∧ Shaped p signs part (givenIn (slot l 0) (min part 1)).length y
theorem size_le (h : Row p) (side : ℕ) : size p side ≤ 1536 ∧ 64 ∣ size p side ∧ Sized p (size p side) ∧ 0 < size p side := by
  have := h.block_eq
  unfold size Sized; split <;> simp; omega
theorem deg_le (h : Row p) : 0 < deg p ∧ deg p ≤ 8 := by have := h.degree.1; unfold Degree at this; omega
theorem origin_at (h : Lays p o A l P) {β : Type} (k part : Usize) {i : ℕ} (hi : i < attempts o * (1 + p.stages.val))
    (hk : k.val = i / (1 + p.stages.val)) (hp : part.val = i % (1 + p.stages.val)) {f : Origin → Result β} {post : β → Prop}
    (hf : f ((origins o)[k.val]!)[part.val]! ⦃ post ⦄) :
    (do let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Origin)) l.from k
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Origin) v part
        f x) ⦃ post ⦄ := by
  obtain ⟨h1, h2⟩ := h.even.lt hi
  obtain ⟨f1, -, -, f2⟩ := h.from_length
  have hk' : k.val < l.from.val.length := by rw [f1, hk]; exact h1
  step as ⟨v, hv⟩
  have hp' : part.val < v.val.length := by rw [hv, f2 _ (List.getElem_mem hk'), hp]; exact h2
  step as ⟨x, hx⟩
  rwa [← h.from, lists, bang_of (a := v.val) (by rw [List.getElem?_map, List.getElem?_eq_getElem hk', hv]; rfl), bang _ hp', ← hx] at hf
theorem side_spec (part : Usize) : lift (UScalar.cast_fromBool .Usize (part > 0#usize)) ⦃ s => s.val = min part.val 1 ⦄ := by
  by_cases c : part > 0#usize
  · have : 0 < part.val := c
    simp only [lift, c, UScalar.cast_fromBool, decide_true, if_true, spec_ok]
    rw [Nat.min_eq_right this]; exact usize_mk_val 1 (by scalar_tac)
  · have : ¬ 0 < part.val := c
    simp only [lift, c, UScalar.cast_fromBool, decide_false, spec_ok, Bool.false_eq_true, if_false]
    rw [show part.val = 0 by omega]; exact usize_mk_val 0 (by scalar_tac)
theorem given_at (L : Slot) (side : Usize) (hs : side.val < 2) : Array.index_usize L.carried side ⦃ v => nats v.val = givenIn L side.val ⦄ := by
  have := L.carried.property
  step as ⟨v, hv⟩
  rw [givenIn, lists, bang_of (a := v.val) (by rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), hv]; rfl)]
theorem slot_at (h : Lays p o A l P) (s : Usize) (hs : s.val < p.slots.val) :
    l.slots.index_usize s ⦃ v => v = slot l s.val ⦄ := by
  have := h.slots.1
  step as ⟨v, hv⟩
  rw [slot, bang _ (by omega), hv]
theorem placed_spec (h : Row p) (held : Slice pool.Held) (places : Slice Usize) (all part vectors m : Usize) (rank : Option Usize)
    (hp : ∀ i ∈ places.val, i.val < held.val.length) (hm : m.val = deg p) :
    batch.placed pool.Held.Insts.Nunatak_coresItemsHolds p held places all part vectors m rank ⦃ r =>
      (r = true ↔ ∃ y, (heldAt held places)[all.val]? = some y ∧ Shaped p rank.isSome part.val vectors.val y) ⦄ := by
  obtain ⟨g1, g2⟩ := heldAt_get hp
  have := deg_le h
  have := (size_le h (min part.val 1)).1
  unfold batch.placed
  refine spec_bind (Pₘ := fun n => n.val = size p (min part.val 1)) ?_ fun n hn => ?_
  · split
    · rename_i c; simp [c, size, profile.NONCE]
    · rename_i c
      have : part.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
      exact spec_mono (block_spec h) fun r e => by rw [e, size, if_neg (by omega)]
  · dsimp only
    split
    · rename_i c
      have c' : all.val < places.val.length := by simpa using c
      step as ⟨i, hi⟩
      have := hp i (hi ▸ List.getElem_mem c')
      step as ⟨t, ht⟩
      simp only [pool.Held.Insts.Nunatak_coresItemsHolds.item, bind_tc_ok]
      refine spec_mono (fits_spec _ _ _ _ _ _ (by omega) (by omega)) fun r e => ?_
      subst hi
      rw [e, g2 _ c', ← ht, hm, hn]
      simp [Shaped]
    · rename_i c
      have c' : ¬ all.val < places.val.length := by simpa using c
      simp [List.getElem?_eq_none (show (heldAt held places).length ≤ all.val by omega)]
theorem carried_spec (h : Lays p o A l P) (held : Slice pool.Held) (places : Slice Usize) (m : Usize) (rank : Option Usize)
    (hp : ∀ i ∈ places.val, i.val < held.val.length) (hm : m.val = deg p) :
    batch.carried pool.Held.Insts.Nunatak_coresItemsHolds p l held places m rank ⦃ r =>
      (r.isSome ↔ ∀ i < attempts o * (1 + p.stages.val), Fitting p o l (heldAt held places) rank.isSome i) ∧
      ∀ u ∈ r, u.val = tally o 0 true + tally o 1 true ⦄ := by
  have E := h.even
  have := E.2.1; have := E.2.2.1; have := h.row.slots_le
  have f1 := h.from_length.1
  have b : attempts o * (1 + p.stages.val) ≤ 64 * 7 := Nat.mul_le_mul (by omega) (by omega)
  unfold batch.carried
  step as ⟨π, hπ⟩
  have : l.from.len.val * π.val ≤ Usize.max := by rw [vec_len_val, f1, hπ]; scalar_tac
  step as ⟨N, hN⟩
  rw [vec_len_val, f1, hπ] at hN
  refine spec_bind (Pₘ := fun r => r.1.val = seenAll o N.val ∧ (r.2 = true ↔ ∀ i < N.val, Fitting p o l (heldAt held places) rank.isSome i))
    ?_ ?_
  · unfold batch.carried_loop
    refine index_loop _ (fun n (s : Usize × Bool) => s.1.val = seenAll o n ∧
      (s.2 = true ↔ ∀ i < n, Fitting p o l (heldAt held places) rank.isSome i)) _ _ _ _ (by simp) (by simp [seenAll]) ?_ ?_
    · rintro i it it' ⟨used, good⟩ hi e ⟨h1, h2⟩
      dsimp only at h1 h2
      rw [hN] at hi
      simp only [batch.carried_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨k, hk⟩
      step as ⟨c, hc⟩
      step as ⟨part, hpart⟩
      rw [ha] at hk; rw [hc] at hpart
      refine origin_at h k part hi hk hpart ?_
      have og := E.origin hi
      have sc := (E.succ hi 0).2
      rw [← hk, ← hpart] at og
      split at og
      · rename_i some
        obtain ⟨x, all, og, -, hall⟩ := og
        rw [og, if_pos some] at *
        dsimp only
        step with slot_at h as ⟨s, hs⟩
        step with side_spec as ⟨side, hside⟩
        step with given_at as ⟨v, hv⟩
        step with placed_spec h.row as ⟨r, hr⟩
        have := (seen_le o 0 i.val).2
        step as ⟨u, hu⟩
        refine ⟨_, rfl, by dsimp only; omega, ?_⟩
        have e' : v.len.val = (givenIn (slot l 0) (min part.val 1)).length := by rw [← hside, ← show s = slot l 0 from hs, ← hv]; simp [nats]
        rw [Bool.and_eq_true, h2, hr, Nat.forall_lt_succ_right, Fitting, ← hpart, hall, e']
        simp [some]
      · rename_i none
        obtain ⟨x, og⟩ := og
        rw [og, if_neg none] at *
        refine spec_ok _ |>.2 ⟨_, rfl, by dsimp only; omega, ?_⟩
        rw [h2, Nat.forall_lt_succ_right, Fitting]
        simp [none]
    · rintro it it' ⟨used, good⟩ e hI
      simp only [batch.carried_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, hI⟩
  · rintro ⟨used, good⟩ ⟨h1, h2⟩
    rw [hN] at h1 h2
    rw [(E.last 0).2] at h1
    cases good <;> simp_all

end Refine.NunatakCores.Prep.Join
