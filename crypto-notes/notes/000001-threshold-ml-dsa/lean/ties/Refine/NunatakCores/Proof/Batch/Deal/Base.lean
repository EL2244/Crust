import Refine.NunatakCores.Proof.Batch.Base
/-! # Digits that wait, and sums of planes -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)

/-- The vectors from number k on hold the bits of the numbers l. -/
def Left (d : List (alloc.vec.Vec U64)) (n k : ℕ) (l : List ℕ) : Prop := d.length = n ∧ ∀ e (h : e < d.length), k ≤ e → BitOf d[e].val e l
theorem Left.of {d : List (alloc.vec.Vec U64)} {n : ℕ} {l : List ℕ} (h1 : d.length = n)
    (h2 : ∀ x ∈ d.zipIdx, x.1.val.length = (l.length + 63) / 64 ∧ ∀ i, bit x.1.val i = (l[i]!).testBit x.2) : Left d n 0 l :=
  ⟨h1, fun e h _ => h2 (d[e], e) (List.mem_zipIdx_iff_getElem?.2 (by simp))⟩
theorem Left.set {d : List (alloc.vec.Vec U64)} {n k e : ℕ} {l : List ℕ} (h : Left d n k l) (he : k ≤ e + 1) (v) : Left (d.set e v) n (e + 1) l :=
  ⟨by simpa using h.1, fun i hi hk => by
    rw [List.getElem_set_ne (by omega)]; exact h.2 i (by simpa using hi) (by omega)⟩
theorem Left.mono {d : List (alloc.vec.Vec U64)} {n k k' : ℕ} {l : List ℕ} (h : Left d n k l) (hk : k ≤ k') : Left d n k' l :=
  ⟨h.1, fun e he h' => h.2 e he (hk.trans h')⟩
theorem nats_at (l : List Usize) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := by
  rw [getElem!_pos _ _ (by simpa [nats] using h)]; simp [nats]

theorem weighed_length (c : ℕ) (rows : List (List ℕ)) (a : List ℕ) : (weighed c rows a).length = a.length := by simp [weighed]
theorem weighed_nil (c : ℕ) (a : List ℕ) : weighed c [] a = a := by
  refine List.ext_getElem (weighed_length ..) fun i _ _ => by simp [weighed]
theorem weighed_le {c m : ℕ} {rows : List (List ℕ)} {a : List ℕ} (h : ∀ row ∈ rows, ∀ i : ℕ, row[i]! ≤ 1) (ha : ∀ v ∈ a, v ≤ m) :
    ∀ v ∈ weighed c rows a, v + c ≤ m + c * 2 ^ rows.length := by
  have key : ∀ (rows : List (List ℕ)) (i : ℕ), (∀ row ∈ rows, ∀ i : ℕ, row[i]! ≤ 1) →
      (rows.mapIdx fun e row => c * 2 ^ e * row[i]!).sum + c ≤ c * 2 ^ rows.length := by
    intro rows i h
    induction rows using List.reverseRecOn with
    | nil => simp
    | append_singleton l row ih =>
      have := ih fun r hr => h r (by simp [hr])
      have h1 := Nat.mul_le_mul_left (c * 2 ^ l.length) (h row (by simp) i)
      simp only [List.mapIdx_append, List.sum_append, List.mapIdx_cons, List.mapIdx_nil, List.sum_cons, List.sum_nil, List.length_append,
        List.length_singleton, pow_succ, Nat.zero_add, ← Nat.mul_assoc] at *
      omega
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  have := key rows i h
  have := ha _ (List.getElem_mem (show i < a.length by simpa [weighed] using hi))
  simp only [weighed, List.getElem_mapIdx]
  omega
theorem HoldsBits.le_one {m : ℕ} {w : List U64} {l : List ℕ} (h : HoldsBits m w l) (i : ℕ) : l[i]! ≤ 1 := by
  by_cases hi : i < l.length
  · rw [h.at.2 i hi]; exact Bool.toNat_le _
  · rw [getElem!_neg l i hi]; exact Nat.zero_le _
/-- One more plane, where no sum passes 2^32. -/
theorem add_row (W : Words64) {m c k : ℕ} {rows : List (List ℕ)} {row a : List ℕ} (v : Slice U32) (w : Slice U64) (g : U32)
    (hv : nats v.val = weighed c rows a) (hw : HoldsBits m w.val row) (hl : row.length = a.length) (ha : a.length < 2 ^ 32)
    (hg : g.val = c * 2 ^ rows.length) (hr : ∀ r ∈ rows, ∀ i : ℕ, r[i]! ≤ 1) (hm : ∀ x ∈ a, x ≤ k) (hk : k + c * 2 ^ (rows.length + 1) < 2 ^ 32) :
    values.add_plane v w g ⦃ r => nats r.val = weighed c (rows ++ [row]) a ⦄ := by
  have lv : v.val.length = a.length := by rw [← weighed_length c rows a, ← hv]; simp [nats]
  have lw := hw.at.1
  refine spec_mono (add_plane_spec W v w g (by omega) (by omega)) fun r e => ?_
  rw [e, hv, hg]
  refine List.ext_getElem (by simp [weighed]) fun i h1 h2 => ?_
  have hi : i < a.length := by simpa [weighed] using h2
  have b := weighed_le (c := c) (rows := rows ++ [row]) (a := a) (fun r hr' => by
    rcases List.mem_append.1 hr' with h | h
    · exact hr r h
    · rw [List.mem_singleton.1 h]; exact hw.le_one) hm _ (List.getElem_mem h2)
  simp only [weighed, List.getElem_mapIdx, List.mapIdx_append, List.sum_append, List.mapIdx_cons, List.mapIdx_nil, List.sum_cons, List.sum_nil,
    List.length_append, List.length_singleton, Nat.zero_add, Nat.add_zero] at b ⊢
  simp only [← hw.at.2 i (by omega)]
  omega
theorem take_succ' {α : Type} [Inhabited α] (l : List α) (e : ℕ) (h : e < l.length) : l.take (e + 1) = l.take e ++ [l[e]!] := by
  rw [getElem!_pos l e h, List.take_succ_eq_append_getElem h]

/-! ## The places of a slot -/
theorem sized_size (p : Profile) (side : ℕ) : Sized p (size p side) := by unfold size Sized; split <;> simp
theorem size_pos {p : Profile} (h : Row p) (side : ℕ) : 0 < size p side ∧ size p side ≤ 1536 := by
  have := h.block_eq; unfold size; split <;> omega
theorem Lower.runs_at {P p o r s l} (h : Lower P p o r s l) {side : ℕ} (hs : side < 2) :
    pairs l.runs.val[side]! = NunatakCores.runs p (size p side) s ∧ (l.counts.val[side]!).val = placesIn p side s := by
  obtain ⟨h1, h2⟩ := h.runs
  have a := l.runs.property; have b := l.counts.property
  match hr : l.runs.val, hc : l.counts.val, side, hs with
  | [u, v], [c, d], 0, _ => simp_all [size, nats]
  | [u, v], [c, d], 1, _ => simp_all [size, nats]
  | [], _, _, _ | [_], _, _, _ | _ :: _ :: _ :: _, _, _, _ => simp_all
  | _, [], _, _ | _, [_], _, _ | _, _ :: _ :: _ :: _, _, _ => simp_all [nats]
/-- gather and scatter on the places of a slot. -/
theorem gather_slot (W : Words64) {p : Profile} (h : Row p) {side s : ℕ} (hs : s < p.slots.val) (all : Slice U32) (n : Usize) (v : alloc.vec.Vec (Usize × Usize))
    (hn : n.val = size p side) (hv : pairs v = runs p (size p side) s) (ha : all.val.length < 2 ^ 32) :
    values.gather core.marker.CopyU32 all n v ⦃ r => r.val = toSlot p (size p side) s all.val ⦄ := by
  have e := h.spread_runs (sized_size p side) hs
  have := inSlot_length p (size p side) s
  have := size_pos h side
  refine spec_mono (gather_spec W _ (fun _ => rfl) all n v (by rw [hv, e]; omega) (by omega) ha (by rw [hv, hn]; exact h.within (sized_size p side) hs)) fun r er => ?_
  rw [er, hv, e, hn, toSlot]
theorem scatter_slot (W : Words64) {p : Profile} (h : Row p) {side s : ℕ} (hs : s < p.slots.val) (all part : Slice U32) (n : Usize)
    (v : alloc.vec.Vec (Usize × Usize)) (hn : n.val = size p side) (hv : pairs v = runs p (size p side) s) (ha : all.val.length < 2 ^ 32)
    (hp : all.val.length / size p side * placesIn p side s ≤ part.val.length) :
    values.scatter core.marker.CopyU32 all n v part ⦃ r => r.val = fromSlot p (size p side) s part.val all.val ⦄ := by
  have e := h.spread_runs (sized_size p side) hs
  have := inSlot_length p (size p side) s
  have := size_pos h side
  refine spec_mono (scatter_spec W _ (fun _ => rfl) all n v part (by rw [hv, e]; omega) (by omega) ha
    (by rw [hv, hn]; exact h.within (sized_size p side) hs) (by rw [hv, e]; exact inSlot_nodup ..) (by rw [hv, e, hn]; exact hp)) fun r er => ?_
  rw [er, hv, e, hn, fromSlot]
theorem toSlot_length {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (all : List T) :
    (toSlot p n s all).length = all.length / n * (inSlot p n s).length := by simp [toSlot, gathered, List.length_flatMap]
theorem fromSlot_length {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (part all : List T) : (fromSlot p n s part all).length = all.length := by
  simp [fromSlot, scattered]
theorem nats_toSlot (p : Profile) (n s : ℕ) (all : List U32) : nats (toSlot p n s all) = toSlot p n s (nats all) := gathered_map (fun a : U32 => a.val) rfl ..
theorem nats_fromSlot (p : Profile) (n s : ℕ) (part all : List U32) : nats (fromSlot p n s part all) = fromSlot p n s (nats part) (nats all) :=
  scattered_map (fun a : U32 => a.val) rfl ..
theorem getD_prop {T : Type} [Inhabited T] {P : T → Prop} {l : List T} (h0 : P default) (h : ∀ a ∈ l, P a) (i : ℕ) : P l[i]! := by
  by_cases hi : i < l.length
  · rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem hi)
  · rw [getElem!_neg l i hi]; exact h0
theorem toSlot_all {T : Type} [Inhabited T] {P : T → Prop} {p : Profile} {n s : ℕ} {all : List T} (h0 : P default) (h : ∀ a ∈ all, P a) :
    ∀ a ∈ toSlot p n s all, P a := by
  simp only [toSlot, gathered, List.mem_flatMap, List.mem_map]
  rintro _ ⟨_, _, _, _, rfl⟩
  exact getD_prop h0 h _
theorem fromSlot_all {T : Type} [Inhabited T] {P : T → Prop} {p : Profile} {n s : ℕ} {part all : List T} (h0 : P default) (h : ∀ a ∈ all, P a)
    (h' : ∀ a ∈ part, P a) : ∀ a ∈ fromSlot p n s part all, P a := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  simp only [fromSlot, scattered, List.getElem_mapIdx]
  split
  · exact getD_prop h0 h' _
  · exact h _ (List.getElem_mem _)

end Refine.NunatakCores.Prep
