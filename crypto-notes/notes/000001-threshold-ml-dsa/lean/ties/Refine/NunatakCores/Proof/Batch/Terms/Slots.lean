import Refine.NunatakCores.Proof.Batch.Base
import Refine.NunatakCores.Proof.Batch.Ring.Cells
/-! # Slots, sums of bits and bounds -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin Layout Slot Fresh Piece)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
namespace Terms

theorem sized_size_in (p : Profile) (side : ℕ) : Sized p (size p side) := by unfold size Sized; split <;> simp
theorem get_all {α : Type} [Inhabited α] {P : α → Prop} {l : List α} (h0 : P default) (h : ∀ a ∈ l, P a) (i : ℕ) : P l[i]! := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; exact h0
theorem mapIdx_all {α β : Type} {P : β → Prop} {l : List α} {f : ℕ → α → β} (h : ∀ i, ∀ a ∈ l, P (f i a)) : ∀ b ∈ l.mapIdx f, P b := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hb
  exact h i _ (List.getElem_mem hi)
@[simp] theorem fromSlot_length_in {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (part all : List T) : (fromSlot p n s part all).length = all.length := by
  simp [fromSlot, scattered]
theorem fromSlot_all_in {T : Type} [Inhabited T] {P : T → Prop} {p : Profile} {n s : ℕ} {part all : List T} (h0 : P default) (h1 : ∀ a ∈ part, P a)
    (h2 : ∀ a ∈ all, P a) : ∀ a ∈ fromSlot p n s part all, P a := mapIdx_all fun i a ha => by
  split
  exacts [get_all h0 h1 _, h2 a ha]
theorem toSlot_length_in {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (all : List T) :
    (toSlot p n s all).length = all.length / n * (inSlot p n s).length := runs_length _ _ _ fun _ => by simp
theorem toSlot_all_in {T : Type} [Inhabited T] {P : T → Prop} {p : Profile} {n s : ℕ} {all : List T} (h0 : P default) (h : ∀ a ∈ all, P a) :
    ∀ a ∈ toSlot p n s all, P a := by
  intro a ha
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 ha
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  exact get_all h0 h _
@[simp] theorem placed_length {T : Type} [Inhabited T] (o : List Origin) (n : ℕ) (new old : List T) : (placed o n new old).length = old.length := by
  simp [placed]
theorem placed_all {T : Type} [Inhabited T] {P : T → Prop} {o : List Origin} {n : ℕ} {new old : List T} (h0 : P default) (h1 : ∀ a ∈ new, P a)
    (h2 : ∀ a ∈ old, P a) : ∀ a ∈ placed o n new old, P a := mapIdx_all fun i a ha => by
  split
  exacts [get_all h0 h1 _, h2 a ha]

variable {p : Profile}
/-- scatter on the runs of a slot. -/
theorem scatter_slot_in (W : Words64) {T : Type} [Inhabited T] (copy : core.marker.Copy T) (hc : ∀ x, copy.cloneInst.clone x = .ok x) (hp : Row p)
    {s c : ℕ} (all part : Slice T) (n : Usize) (v : alloc.vec.Vec (Usize × Usize)) (hn : Sized p n.val) (hs : s < p.slots.val)
    (hv : pairs v = runs p n.val s) (ha : all.val.length = c * n.val) (hc' : c ≤ 512) (hl : c * (inSlot p n.val s).length ≤ part.val.length) :
    values.scatter copy all n v part ⦃ r => r.val = fromSlot p n.val s part.val all.val ⦄ := by
  have e : spread (pairs v) = inSlot p n.val s := hv ▸ hp.spread_runs hn hs
  have h1 := inSlot_length p n.val s
  have h2 : 0 < n.val ∧ n.val ≤ 1536 := by have := hn.mem (.inl hp); simp at this; omega
  have h3 : c * n.val ≤ 512 * 1536 := Nat.mul_le_mul hc' h2.2
  refine spec_mono (scatter_spec W copy hc all n v part (by rw [e]; omega) h2.1 (by omega) (hv ▸ hp.within hn hs) (e ▸ inSlot_nodup ..)
    (by rw [e, ha, Nat.mul_div_cancel _ h2.1]; exact hl)) fun r h => ?_
  rw [h, e, fromSlot]
theorem gather_slot_in (W : Words64) {T : Type} [Inhabited T] (copy : core.marker.Copy T) (hc : ∀ x, copy.cloneInst.clone x = .ok x) (hp : Row p)
    {s : ℕ} (all : Slice T) (n : Usize) (v : alloc.vec.Vec (Usize × Usize)) (hn : Sized p n.val) (hs : s < p.slots.val)
    (hv : pairs v = runs p n.val s) (ha : all.val.length < 2 ^ 32) : values.gather copy all n v ⦃ r => r.val = toSlot p n.val s all.val ⦄ := by
  have e : spread (pairs v) = inSlot p n.val s := hv ▸ hp.spread_runs hn hs
  have h1 := inSlot_length p n.val s
  have h2 : 0 < n.val ∧ n.val ≤ 1536 := by have := hn.mem (.inl hp); simp at this; omega
  refine spec_mono (gather_spec W copy hc all n v (by rw [e]; omega) h2.1 ha (hv ▸ hp.within hn hs)) fun r h => ?_
  rw [h, e, toSlot]
theorem HoldsQ.fromSlot {n s : ℕ} {part all : List U32} {a b : List Fq} (h1 : HoldsQ part a) (h2 : HoldsQ all b) :
    HoldsQ (fromSlot p n s part all) (fromSlot p n s a b) :=
  ⟨fromSlot_all_in (P := fun x : U32 => x.val < q) (by decide) h1.1 h2.1, by rw [Prep.fromSlot, scattered_map res rfl, h1.2, h2.2, Prep.fromSlot]⟩
theorem HoldsQ.toSlot {n s : ℕ} {all : List U32} {b : List Fq} (h : HoldsQ all b) : HoldsQ (toSlot p n s all) (toSlot p n s b) :=
  ⟨toSlot_all_in (P := fun x : U32 => x.val < q) (by decide) h.1, by rw [Prep.toSlot, gathered_map res rfl, h.2, Prep.toSlot]⟩
theorem holdsQ_zeros (n : ℕ) : HoldsQ (List.replicate n 0#u32) (List.replicate n 0) :=
  ⟨fun x hx => by rw [List.eq_of_mem_replicate hx]; decide, by simp [res]⟩

/-- The fields of slot s. -/
theorem slot_at_in {l : Layout} (s : Usize) (hs : s.val < l.slots.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Slot) l.slots s ⦃ x => x = slot l s.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, slot, getElem!_pos]
section
variable {P : Plan} {o : items.Order} {r : Roles} {s : ℕ} {L : Slot}
theorem runs_at_in (h : Lower P p o r s L) (i : Usize) (hi : i.val < 2) :
    Array.index_usize L.runs i ⦃ v => pairs v = runs p (size p i.val) s ⦄ := by
  have := L.runs.property
  step as ⟨v, hv⟩
  have e := List.getElem_of_eq h.runs.1 (i := i.val) (by simpa [this] using hi)
  rw [List.getElem_map, ← hv] at e
  rw [e]
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with c | c <;> simp [c, size]
theorem counts_at (h : Lower P p o r s L) (i : Usize) (hi : i.val < 2) :
    Array.index_usize L.counts i ⦃ v => v.val = placesIn p i.val s ⦄ := by
  have := L.counts.property
  step as ⟨v, hv⟩
  have e := List.getElem_of_eq h.runs.2 (i := i.val) (by simpa [this] using hi)
  simp only [nats, List.getElem_map] at e
  rw [hv, e]
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with c | c <;> simp [c]
end
theorem placesIn_le (hp : Row p) (side s : ℕ) : placesIn p side s ≤ size p side ∧ size p side ≤ 1536 :=
  ⟨inSlot_length .., by have := hp.block_eq; unfold size; split <;> omega⟩
theorem lanes_le (hp : Row p) {o : items.Order} (ho : attempts o ≤ 64) (side s : ℕ) : lanes p o side s ≤ 64 * 6 * 1536 := by
  have := placesIn_le hp side s
  have := hp.block_eq
  exact Nat.mul_le_mul (Nat.mul_le_mul ho (by split <;> omega)) (by omega)

/-! ## Sums of bits -/
@[simp] theorem weighed_length_in (c : ℕ) (rows : List (List ℕ)) (a : List ℕ) : (weighed c rows a).length = a.length := by simp [weighed]
theorem weighed_nil_in (c : ℕ) (a : List ℕ) : weighed c [] a = a := List.ext_getElem (by simp) fun i _ _ => by simp [weighed]
theorem weighed_snoc (c : ℕ) (rows : List (List ℕ)) (row a : List ℕ) :
    weighed c (rows ++ [row]) a = (weighed c rows a).mapIdx fun i x => x + c * 2 ^ rows.length * row[i]! :=
  List.ext_getElem (by simp) fun i _ _ => by simp [weighed, List.mapIdx_append, Nat.add_assoc]
theorem weighed_lt {rows : List (List ℕ)} (h : ∀ row ∈ rows, ∀ a ∈ row, a ≤ 1) (n : ℕ) :
    ∀ a ∈ weighed 1 rows (List.replicate n 0), a < 2 ^ rows.length := by
  induction rows using List.reverseRecOn with
  | nil => intro a ha; rw [weighed_nil_in] at ha; rw [List.eq_of_mem_replicate ha]; simp
  | append_singleton rows row ih =>
    rw [weighed_snoc]
    refine mapIdx_all fun i a ha => ?_
    have h1 := ih (fun r hr => h r (by simp [hr])) a ha
    have h2 : row[i]! ≤ 1 := get_all (P := (· ≤ 1)) (by decide) (h row (by simp)) i
    have h3 : 2 ^ rows.length * row[i]! ≤ 2 ^ rows.length * 1 := Nat.mul_le_mul_left _ h2
    rw [List.length_append, List.length_singleton, pow_succ, Nat.one_mul]; omega
theorem digitsOf_le (v : Vec) : ∀ a ∈ digitsOf v, a ≤ 1 := by
  intro a ha
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
  split <;> omega
theorem known_le {x : Party} {w c : ℕ} {v : List ℕ} (h : known x w c = .ok v) : ∀ a ∈ v, a ≤ 1 := by
  simp only [known, bind_ok, pure_ok] at h; obtain ⟨_, _, rfl⟩ := h; exact digitsOf_le _
theorem shownBits_le {P : Plan} {y : ℕ → Vec} {w c : ℕ} {v : List ℕ} (h : shownBits P y w c = .ok v) : ∀ a ∈ v, a ≤ 1 := by
  simp only [shownBits, bind_ok, pure_ok] at h; obtain ⟨_, _, rfl⟩ := h; exact digitsOf_le _
theorem mapM_all {α β : Type} [Inhabited α] [Inhabited β] {f : α → Halts β} {l : List α} {r : List β} {P : β → Prop} (h : l.mapM f = .ok r)
    (hf : ∀ a b, f a = .ok b → P b) : ∀ b ∈ r, P b := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨h1, h2⟩ := mapM_ok h
  rw [← getElem!_pos r i hi]
  exact hf _ _ (h2 i (h1 ▸ hi))
/-- Clearing a secret vector leaves it empty. -/
theorem wipe (z : zeroize.Zeroizing (alloc.vec.Vec U32)) : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
    (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) z ⦃ r => r.val.val = [] ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns _ Mldsa.u32_returns z.val.val
  simp [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

end Terms
end Refine.NunatakCores.Prep
