import Refine.SeedEngine.Proof.Rings.Laws
import Refine.SeedEngine.Proof.Bundle.Weights
/-! # Lanes of planes, and the numbers of slots -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {m n : ℕ}

theorem planesAt_nats (count : ℕ) (l : List U64) (i : ℕ) : planesAt m n count (nats l) i = laneG m n count l i := rfl
theorem laneG_congr {count count' i i' : ℕ} {l l' : List U64} (h : ∀ c < m, (nats l)[c * count + i]! = (nats l')[c * count' + i']!) :
    laneG m n count l i = laneG m n count' l' i' := along_congr _ fun c hc => by rw [h c hc]
theorem laneG_zero {count i : ℕ} {l : List U64} (h : ∀ x ∈ l, x = 0#u64) : laneG m n count l i = 0 := by
  unfold laneG along
  refine sum_eq_zero fun c _ => ?_
  have : (nats l)[c * count + i]! = 0 := by
    rw [Residue.nats_get]
    by_cases e : c * count + i < l.length
    · rw [getElem!_pos l _ e, h _ (List.getElem_mem e)]; rfl
    · rw [getElem!_neg l _ e]; rfl
  simp only [this, Nat.cast_zero, zero_mul]
theorem plane_lt {count c i : ℕ} (hc : c < m) (hi : i < count) : c * count + i < m * count := by
  have := Nat.mul_le_mul_right count (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at this; omega
/-- A list of m count items, plane by plane. -/
theorem by_planes {count : ℕ} {L : List ℕ} (h : L.length = m * count) :
    L = (List.range m).flatMap fun c => (List.range count).map fun i => L[c * count + i]! := by
  induction m generalizing L with
  | zero => simpa using h
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have h1 : (L.take (m * count)).length = m * count := by rw [List.length_take, h, Nat.succ_mul]; omega
    conv_lhs => rw [← List.take_append_drop (m * count) L, ih h1]
    congr 1
    · refine List.flatMap_congr fun c hc => List.map_congr_left fun i hi => ?_
      have := plane_lt (List.mem_range.1 hc) (List.mem_range.1 hi)
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, this]
    · refine List.ext_getElem (by simp [h, Nat.succ_mul]) fun i h1 h2 => ?_
      have : m * count + i < L.length := by simp at h1; omega
      simp [this]
theorem ringPlanes_congr {count : ℕ} {y z : ℕ → GR m n} (h : ∀ i < count, y i = z i) : ringPlanes m n count y = ringPlanes m n count z := by
  unfold ringPlanes
  congr 1
  exact List.flatMap_congr fun c _ => List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]
theorem coords_lane (hm : Degree m) (hn : 1 ≤ n) (count : ℕ) (l : List U64) (i : ℕ) {c : ℕ} (hc : c < m) :
    (coordsG m n (laneG m n count l i))[c]! = (nats l)[c * count + i]! % 2 ^ n := coordsOn_get (monic_G hm n) (degree_G hm hn) _ hc
/-- put_wide writes the planes of the points. -/
theorem pack_planes (hm : Degree m) (hn : 1 ≤ n) {count : ℕ} {l : List U64} (h : l.length = m * count) :
    pack n ((nats l).map (· % 2 ^ n)) = ringPlanes m n count (laneG m n count l) := by
  unfold ringPlanes
  congr 1
  rw [by_planes (m := m) (count := count) (L := (nats l).map _) (by simp [h])]
  refine List.flatMap_congr fun c hc => List.map_congr_left fun i hi => ?_
  have := plane_lt (List.mem_range.1 hc) (List.mem_range.1 hi)
  rw [coords_lane hm hn _ _ _ (List.mem_range.1 hc), getElem!_pos _ _ (by simpa [h] using this), List.getElem_map,
    getElem!_pos (nats l) _ (by simpa [h] using this)]
theorem ringPlanes_length (count : ℕ) (y : ℕ → GR m n) : (ringPlanes m n count y).length = (m * count * n + 7) / 8 := by
  simp [ringPlanes, pack, List.length_flatMap]

/-- The number of slot s. -/
def slotNum (t : keys.Terms) (s : ℕ) : ℕ := if s = 0 then 0 else t.n.val + s
theorem slotG_eq (t : keys.Terms) (n s : ℕ) : slotG t n s = inG (degreeOf t) n (slotNum t s) := by
  unfold slotG slotNum; split <;> simp [inG]
theorem slotNum_lt {t : keys.Terms} (h : Valid t) {s : ℕ} (hs : s < t.slots.val) : slotNum t s < 2 ^ degreeOf t := by
  have := (degree_of h).2
  unfold slotNum; split <;> omega
theorem slot_val (t : keys.Terms) (s : Usize) (h : Valid t) (hs : s.val < t.slots.val) :
    keys.Terms.slot t s ⦃ r => r.val = slotNum t s.val ⦄ :=
  spec_mono (slot_spec t s h hs) fun _ e => inE_inj (degree_of h).1 e.1 (slotNum_lt h hs) (e.2.trans (slotE_eq t _))
theorem valid_bounds {t : keys.Terms} (h : Valid t) : t.n.val ≤ 31 ∧ 1 ≤ t.slots.val ∧ t.slots.val ≤ 16 ∧ 2 ≤ degreeOf t ∧ degreeOf t ≤ 8 := by
  have := (degree_of h).1.bounds
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  omega

/-- Place number i of round r, as the loops over a round read it. -/
theorem round_at {β : Type} {P : Plan} (r i : Usize) (h : RoundOk P r.val) (hi : i.val < (places P r.val).length)
    {f : Step → Result β} {post : β → Prop} (hf : f (step P (places P r.val)[i.val]) ⦃ post ⦄) :
    (do let a ← r - 1#usize; let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) P.rounds a
        let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) P.steps p; f s) ⦃ post ⦄ := by
  obtain ⟨h1, h2⟩ := h.round
  step as ⟨a, ha⟩
  step with places_at a ha h1 h2 as ⟨v, hv⟩
  have hl : i.val < v.val.length := by rwa [← hv, nats_length] at hi
  step as ⟨p, hp⟩
  have e : p.val = (places P r.val)[i.val] := by simp [← hv, hp, nats]
  refine spec_bind (step_at p (e ▸ (h.steps _ (List.getElem_mem hi)).1)) ?_
  rintro _ rfl
  exact e ▸ hf
/-- The test on the ring of a place. -/
theorem ring_is (ring : Ring) (n : Usize) (h : 1 ≤ n.val) : ring = .Z n ↔ bitsIn ring = n.val := by
  cases ring <;> simp [bitsIn, UScalar.eq_equiv] <;> omega
theorem packed_is (o : Option Usize) (t : Usize) : o = some t ↔ o.map (·.val) = some t.val := by
  cases o <;> simp [UScalar.eq_equiv]

end Refine.SeedEngine.Batch.Words.Rings
