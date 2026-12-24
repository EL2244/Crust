import Refine.NunatakCores.Proof.Batch.Join.Bits
import Refine.NunatakCores.Proof.Items
/-! # The copies of carried items -/
noncomputable section
namespace Refine.NunatakCores.Prep.Join
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)

theorem name_of_spec (t : batch.Taken) (B : Slice (Array U8 64#usize)) (d rid : Array U8 64#usize) (hl : t.rids.val.length = B.val.length) :
    batch.Taken.name_of t B d rid ⦃ r => r = { t with rids := r.rids } ∧ r.rids.val.length = B.val.length ∧
      ∀ b < B.val.length, r.rids.val[b]! = if B.val[b]! = d then rid else t.rids.val[b]! ⦄ := by
  unfold batch.Taken.name_of batch.Taken.name_of_loop
  refine index_loop _ (fun i (r : batch.Taken) => r = { t with rids := r.rids } ∧ r.rids.val.length = B.val.length ∧
    ∀ b < B.val.length, r.rids.val[b]! = if b < i ∧ B.val[b]! = d then rid else t.rids.val[b]!) _ _ _ _ (by simp) ⟨rfl, hl, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    have hi' : i.val < B.val.length := by simpa using hi
    simp only [batch.Taken.name_of_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [← bang _ hi'] at ha
    simp only [array_eq, bind_tc_ok]
    split
    · rename_i c
      step as ⟨u, back, _, hb⟩
      refine ⟨_, rfl, by rw [h1], by simp [hb, h2], fun b hb' => ?_⟩
      have c' : B.val[i.val]! = d := by rw [← ha]; simpa using c
      simp only [hb, alloc.vec.Vec.set_val_eq]
      by_cases q : b = i.val
      · rw [q, if_pos ⟨by omega, c'⟩]; exact bang_of (by rw [List.getElem?_set_self (by omega)])
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q), ← List.getElem!_eq_getElem?_getD, h3 b hb']
        exact if_congr (and_congr_left fun _ => by omega) rfl rfl
    · rename_i c
      have c' : B.val[i.val]! ≠ d := by rw [← ha]; simpa using c
      refine spec_ok _ |>.2 ⟨_, rfl, h1, h2, fun b hb' => ?_⟩
      rw [h3 b hb']
      refine if_congr (and_congr_left fun z => ⟨by omega, fun y => ?_⟩) rfl rfl
      exact lt_of_le_of_ne (by omega) fun q => c' (q ▸ z)
  · rintro it it' r e ⟨h1, h2, h3⟩
    simp only [batch.Taken.name_of_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1, h2, fun b hb => ?_⟩
    rw [h3 b hb]
    exact if_congr (and_iff_right (by simpa using hb)) rfl rfl
theorem rids_succ (o : items.Order) (H : List items.Item) (n : ℕ) {a : Ident} {y : items.Item} (ha : (carried o)[n]? = some a) (hy : H[n]? = some y)
    (b : ℕ) {d} (hd : (batchesOf o)[b]? = some d) :
    (rids o (H.take (n + 1)))[b]? = if d = a.1 then some (bytes y.rid.val) else (rids o (H.take n))[b]? := by
  have e : (carried o).zip (H.take (n + 1)) = (carried o).zip (H.take n) ++ [(a, y)] := by
    obtain ⟨l1, -⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨l2, -⟩ := List.getElem?_eq_some_iff.1 hy
    refine List.ext_getElem? fun j => ?_
    rcases lt_trichotomy j n with c | rfl | c
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [List.zip, List.getElem?_zipWith, c, show j < n + 1 by omega]
    · rw [List.getElem?_append_right (by simp)]
      simp [List.zip, List.getElem?_zipWith, ha, hy, show min (carried o).length (min j H.length) = j by omega]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  simp only [rids, e, List.getElem?_map, hd, Option.map_some, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.find?_cons]
  by_cases c : d = a.1
  · simp [c]
  · simp [c, Ne.symm c]

/-- A run of y is written at place a. -/
theorem write_run {T β : Type} [Inhabited T] (copy : core.marker.Copy T) (v y : alloc.vec.Vec T) (a b : Usize) (hab : b.val = a.val + y.val.length)
    (hb : b.val ≤ v.val.length) {f : Slice T → (Slice T → alloc.vec.Vec T) → Result β} {post : β → Prop}
    (hf : ∀ s back, ((back s).val.length = v.val.length ∧ ∀ j < v.val.length, (back s).val[j]! =
      if a.val ≤ j ∧ j < b.val then y.val[j - a.val]! else v.val[j]!) → f s back ⦃ post ⦄) :
    (do let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩
        let s2 ← core.slice.Slice.copy_from_slice copy s y.deref
        f s2 back) ⦃ post ⦄ := by
  step as ⟨s, back, s1, s2, s3⟩
  have : s.length = y.deref.length := by rw [s2]; simp; omega
  step as ⟨c, hc⟩
  refine hf c back ⟨by simp [s3], fun j hj => ?_⟩
  rw [s3, hc, deref_val, show (v.setSlice! a.val y.val).val = v.val.setSlice! a.val y.val by simp [alloc.vec.Vec.setSlice!]; rfl]
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]
theorem nonce_of_spec (t : batch.Taken) (y : items.Item) (k : Usize) (n : ℕ) (hn : n ≤ 64) (hk : k.val < n) (h1 : t.nonce.val.val.length = n * 1280)
    (h2 : t.g.val.length = n * 1280) (h3 : t.own.val.val.length = n * 1280) (h4 : t.listed.val.length < 2 ^ 16) (y1 : y.points.val.length = 1280)
    (y2 : y.g.val.length = 1280) (y3 : y.own.val.length ≤ 1280) :
    batch.Taken.values_of t y k 0#usize ⦃ r => r = { t with nonce := r.nonce, g := r.g, own := r.own, listed := r.listed } ∧
      r.listed.val = t.listed.val ++ [y.g] ∧ (r.nonce.val.val.length = n * 1280 ∧ r.g.val.length = n * 1280 ∧ r.own.val.val.length = n * 1280) ∧
      ∀ j < n * 1280, r.nonce.val.val[j]! = (if j / 1280 = k.val then y.points.val[j % 1280]! else t.nonce.val.val[j]!) ∧
        r.g.val[j]! = (if j / 1280 = k.val then y.g.val[j % 1280]! else t.g.val[j]!) ∧
        r.own.val.val[j]! = if j / 1280 = k.val ∧ j % 1280 < y.own.val.length then y.own.val[j % 1280]! else t.own.val.val[j]! ⦄ := by
  have N : profile.NONCE.val = 1280 := by simp [profile.NONCE]
  unfold batch.Taken.values_of
  simp only [if_true, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, vec_clone]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [N] at ha hc
  refine write_run _ _ _ _ _ (by omega) (by omega) fun s1 back1 ⟨l1, e1⟩ => ?_
  step as ⟨a2, ha2⟩
  step as ⟨b2, hb2⟩
  step as ⟨c2, hc2⟩
  rw [N] at ha2 hc2
  refine write_run _ _ _ _ _ (by omega) (by omega) fun s2 back2 ⟨l2, e2⟩ => ?_
  step as ⟨a3, ha3⟩
  step as ⟨b3, hb3⟩
  rw [N] at ha3 hb3
  step as ⟨c3, hc3⟩
  rw [vec_len_val] at hc3
  refine write_run _ _ _ _ _ (by omega) (by omega) fun s3 back3 ⟨l3, e3⟩ => ?_
  step as ⟨u, hu⟩
  refine ⟨hu, by omega, by omega, by omega, fun j hj => ?_⟩
  rw [e1 j (by omega), e2 j (by omega), e3 j (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;> refine if_ctx_congr (by omega) (fun _ => ?_) (fun _ => rfl) <;> congr 1 <;> omega
theorem block_of_spec (t : batch.Taken) (y : items.Item) (k part : Usize) (n b σ : ℕ) (hn : n ≤ 64) (hk : k.val < n) (hb : σ * b = 1536)
    (hp : 0 < part.val ∧ part.val ≤ σ) (h1 : t.core.val.val.length = n * 1536) (y1 : y.points.val.length = b) :
    batch.Taken.values_of t y k part ⦃ r => r = { t with core := r.core } ∧ r.core.val.val.length = n * 1536 ∧
      ∀ j < n * 1536, r.core.val.val[j]! =
        if j / 1536 = k.val ∧ 1 + j % 1536 / b = part.val then y.points.val[j % 1536 % b]! else t.core.val.val[j]! ⦄ := by
  have N : profile.CORE.val = 1536 := by simp [profile.CORE]
  have b1 : part.val * b ≤ 1536 := hb ▸ Nat.mul_le_mul_right _ hp.2
  have b2 : part.val * b = (part.val - 1) * b + b := by
    obtain ⟨c, e⟩ : ∃ c, part.val = c + 1 := ⟨part.val - 1, by omega⟩
    rw [e, Nat.add_sub_cancel]; ring
  have b0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  unfold batch.Taken.values_of
  rw [if_neg (fun e => by have := congrArg UScalar.val e; simp at this; omega)]
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  have : c.val * y.points.len.val ≤ Usize.max := by rw [vec_len_val, y1, hc]; scalar_tac
  step as ⟨d, hd⟩
  rw [vec_len_val, y1, hc] at hd
  rw [N] at ha
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have : part.val * y.points.len.val ≤ Usize.max := by rw [vec_len_val, y1]; scalar_tac
  step as ⟨i5, h5⟩
  rw [vec_len_val, y1] at h5
  rw [N] at h4
  step as ⟨i6, h6⟩
  refine write_run _ _ _ _ _ (by omega) (by omega) fun s1 back1 ⟨l1, e1⟩ => ?_
  refine spec_ok _ |>.2 ⟨rfl, by dsimp only; omega, fun j hj => ?_⟩
  refine (e1 j (by omega)).trans ?_
  have dm := Nat.div_add_mod (j % 1536) b
  have ml := Nat.mod_lt (j % 1536) b0
  have key : j / 1536 = k.val → ((part.val - 1) * b ≤ j % 1536 ∧ j % 1536 < part.val * b ↔ 1 + j % 1536 / b = part.val) := fun _ =>
    ⟨fun z => by rw [Nat.div_eq_of_lt_le z.1 (by rw [Nat.sub_add_cancel hp.1]; exact z.2)]; omega,
      fun z => by rw [b2, ← z, Nat.add_sub_cancel_left, Nat.mul_comm]; omega⟩
  refine if_ctx_congr ⟨fun z => ?_, fun z => ?_⟩ (fun z => ?_) fun _ => rfl
  · have : j / 1536 = k.val := by omega
    exact ⟨this, (key this).1 (by omega)⟩
  · have := (key z.1).2 z.2; omega
  · have := (key z.1).2 z.2
    rw [← z.2, Nat.add_sub_cancel_left, Nat.mul_comm] at hd
    congr 1; omega

variable {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan}
/-- The vectors of all slots and both sides hold the bits of the items G side. -/
def Stocked (p : Profile) (o : items.Order) (l : Layout) (G : ℕ → ℕ → List items.Item)
    (B : List (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U64))) 2#usize)) : Prop :=
  B.length = p.slots.val ∧ ∀ s (h : s < B.length) side, ∀ z ∈ B[s].val[side]?, z.val.val.length = (givenIn (slot l s) side).length ∧
    ∀ e (h : e < z.val.val.length), Filled (deg p) ((tally o side true * placesIn p side s + 63) / 64) z.val.val[e].val fun c =>
      laneBits (G s side) e c (size p side) (inSlot p (size p side) s)
theorem given_facts (h : Lays p o A l P) {s side : ℕ} (hs : s < p.slots.val) (hd : side < 2) :
    (givenIn (slot l s) side).length = (givenIn (slot l 0) side).length ∧
      ∀ w ∈ givenIn (slot l s) side, IsWire P w .Bit (tally o side true * placesIn p side s) := by
  obtain ⟨a, b, e, a1, a2, b1, b2⟩ := (h.lower hs).carried
  obtain ⟨a', b', e', a1', -, b1', -⟩ := (h.lower (show 0 < p.slots.val by omega)).carried
  rw [givenIn, givenIn, e, e']
  obtain rfl | rfl : side = 0 ∨ side = 1 := by omega
  · refine ⟨by simp [nats, a1, a1'], fun w hw => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (a2 i hi).1.1
  · refine ⟨by simp [nats, b1, b1'], fun w hw => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    exact (b2 x hx).1.1
theorem tally_le (h : Lays p o A l P) (side : ℕ) : tally o side true ≤ 448 := by
  have E := h.even
  have := (seen_le o side (attempts o * (1 + p.stages.val))).1
  have : attempts o * (1 + p.stages.val) ≤ 64 * 7 := Nat.mul_le_mul E.2.2.1 E.2.1
  rw [← (E.last side).1]; omega
theorem lanes_le (h : Lays p o A l P) (side s : ℕ) : tally o side true * placesIn p side s ≤ 448 * 1536 :=
  Nat.mul_le_mul (tally_le h side) ((inSlot_length ..).trans (size_le h.row side).1)
theorem runs_at (h : Lays p o A l P) {s : ℕ} (hs : s < p.slots.val) (side : Usize) (hd : side.val < 2) :
    Array.index_usize (slot l s).runs side ⦃ v => pairs v = runs p (size p side.val) s ⦄ ∧
    Array.index_usize (slot l s).counts side ⦃ v => v.val = placesIn p side.val s ⦄ := by
  obtain ⟨e1, e2⟩ := (h.lower hs).runs
  have l1 := (slot l s).runs.property
  have l2 := (slot l s).counts.property
  constructor
  · step as ⟨v, hv⟩
    have := congrArg (·[side.val]?) e1
    rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), ← hv] at this
    obtain z | z : side.val = 0 ∨ side.val = 1 := by omega
    all_goals simpa [z, size] using this
  · step as ⟨v, hv⟩
    have := congrArg (·[side.val]?) e2
    rw [nats, List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), ← hv] at this
    obtain z | z : side.val = 0 ∨ side.val = 1 := by omega
    all_goals simpa [z] using this
theorem bits_of_spec (W : Words64) (h : Lays p o A l P) (t : batch.Taken) (y : items.Item) (side x m : Usize) (G : ℕ → List items.Item)
    (hd : side.val < 2) (hm : m.val = deg p) (hx : x.val = (G side.val).length) (hx' : x.val < tally o side.val true)
    (y1 : y.bits.val.length = (givenIn (slot l 0) side.val).length) (y2 : ∀ v ∈ y.bits.val, v.val.length = deg p * size p side.val / 64)
    (ht : Stocked p o l (fun _ => G) t.bits.val) :
    batch.Taken.bits_of t l y side x m ⦃ r => r = { t with bits := r.bits } ∧
      Stocked p o l (fun _ d => if d = side.val then G d ++ [y] else G d) r.bits.val ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have sl := h.slots.1
  obtain ⟨z1, z2, z3, z4⟩ := size_le h.row side.val
  unfold batch.Taken.bits_of batch.Taken.bits_of_loop
  refine index_loop _ (fun i (r : batch.Taken) => r = { t with bits := r.bits } ∧
    Stocked p o l (fun s d => if s < i ∧ d = side.val then G d ++ [y] else G d) r.bits.val) _ _ _ _ (by simp) ⟨rfl, by simpa using ht⟩ ?_ ?_
  · rintro s it it' r hs' e ⟨h1, h2, h3⟩
    have hs : s.val < p.slots.val := by rw [← sl]; simpa using hs'
    have la := lanes_le h side.val s.val
    have lb : (x.val + 1) * placesIn p side.val s.val ≤ tally o side.val true * placesIn p side.val s.val := Nat.mul_le_mul_right _ hx'
    rw [Nat.add_mul, Nat.one_mul] at lb
    simp only [batch.Taken.bits_of_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slot_at h s hs) fun L hL => ?_
    subst hL
    refine spec_bind (runs_at h hs side hd).1 fun v hv => spec_bind (slot_at h s hs) fun L hL => ?_
    subst hL
    refine spec_bind (runs_at h hs side hd).2 fun c hc => ?_
    have : x.val * c.val ≤ Usize.max := by rw [hc]; omega
    step as ⟨a, ha⟩
    step as ⟨u, back, hu, hback⟩
    have lu := u.property
    step as ⟨z, back1, hz, hback1⟩
    have sp : spread (pairs v) = inSlot p (size p side.val) s.val := by rw [hv, h.row.spread_runs z3 hs]
    obtain ⟨g1, g2⟩ := h3 s.val (by omega) side.val z (by rw [← hu, hz]; exact List.getElem?_eq_getElem _)
    simp only [lt_irrefl, false_and, if_false] at g2
    refine spec_bind (gathered_spec W z.val.slice a m y v (G := G side.val) (n := size p side.val)
      (a := (tally o side.val true * placesIn p side.val s.val + 63) / 64) (hm ▸ deg_le h.row) ⟨z2, z1⟩ (by omega)
      (hv ▸ h.row.within z3 hs) (g1.trans ((given_facts h hs hd).1.trans y1.symm)) (hm ▸ y2) (by rw [ha, hc, hx, sp]; rfl)
      (fun _ => by rw [ha, hc, sp]; unfold placesIn at *; omega) (by rw [sp, hm]; exact g2)) fun w ⟨w1, w2⟩ => ?_
    refine spec_ok _ |>.2 ⟨_, rfl, by rw [h1], by simp [hback, h2], fun s' hs' d q hq => ?_⟩
    simp only [hback, hback1, alloc.vec.Vec.set_val_eq, List.getElem_set] at hq
    split at hq
    · rename_i es
      subst es
      rw [Array.set_val_eq, List.getElem?_set] at hq
      split at hq
      · rename_i ed
        subst ed
        rw [if_pos (lu ▸ hd)] at hq
        obtain rfl := Option.some.inj hq
        rw [sp, hm] at w2
        simp only [Nat.lt_add_one, and_self, if_true]
        exact ⟨w1.trans g1, w2⟩
      · rename_i ed
        have := h3 s.val (by omega) d q (by rw [← hu]; exact hq)
        simpa [Ne.symm ed] using this
    · rename_i es
      have := h3 s' (by simpa [hback] using hs') d q hq
      simpa only [show s' < s.val + 1 ↔ s' < s.val by omega] using this
  · rintro it it' r e ⟨h1, h2, h3⟩
    simp only [batch.Taken.bits_of_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1, h2, fun s hs d q hq => ?_⟩
    have := h3 s hs d q hq
    simpa only [show s < l.slots.len.val by simp; omega, true_and] using this

end Refine.NunatakCores.Prep.Join
