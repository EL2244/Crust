import Refine.Freshet.Proof.Carry.Values
/-! # The base and the columns of a party -/
noncomputable section
namespace Refine.Freshet.Whole.Columns
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatten_get flatten_length cut_flatten)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}

/-- Two lists of 36 values a view with the same elements are equal. -/
theorem eq_rowVals (ok : Y.Ok) {u : Vals} (hu : u.length = 36 * Y.G.V) {r : Fin Y.G.V → Fin 4 → F}
    (h : ∀ v k, ofVals u (36 * v.val + 9 * k.val) = r v k) : u = rowVals r := by
  refine list_ext! (hu.trans (rowVals_length r).symm) fun i hi => ?_
  have hv : i / 36 < Y.G.V := by omega
  have e : i = 36 * (⟨i / 36, hv⟩ : Fin Y.G.V).val + 9 * (⟨i % 36 / 9, by omega⟩ : Fin 4).val + (⟨i % 9, by omega⟩ : Fin 9).val := by
    dsimp only; omega
  rw [e, ← coords_ofVals ok, ← coords_ofVals ok, h, ofVals_rowVals ok]
theorem x_eq (j : Party Y) : Y.G.x j = ((j.val + 1 : ℕ) : F) := map_natCast _ _
/-- The weighted sum of the points of a base is the model's column. -/
theorem blend_rowVals (ok : Y.Ok) {B : Finset (Party Y)} {base : List ℕ} (nd : base.Nodup) (hB : ∀ i, i ∈ base ↔ ∃ b ∈ B, b.val + 1 = i)
    {rows : List Vals} {a : ℕ} {r : Party Y → Fin Y.G.V → Fin 4 → F}
    (h : ∀ b ∈ B, ∀ k < 36 * Y.G.V, (rows[b.val]!)[a + k]! = (rowVals (r b))[k]!) (j : Party Y) :
    blend (rowsAt rows base) (lagrange (points base) (j.val + 1 : ℕ)) a (36 * Y.G.V) =
      rowVals fun v c => ∑ b ∈ B, Locks.lag Y.G.x B b (Y.G.x j) * r b v c := by
  have inj : Injective fun b : Party Y => b.val + 1 := fun b b' e => Fin.ext (Nat.succ.inj e)
  have eB : base.toFinset = B.image fun b => b.val + 1 := Finset.ext fun i => by simp only [List.mem_toFinset, hB, Finset.mem_image]
  refine eq_rowVals ok (blend_length ..) fun v c => ?_
  have hv := v.isLt; have hc := c.isLt
  let r' (i : ℕ) : F := ofVals rows[i - 1]! (a + (36 * v.val + 9 * c.val))
  rw [Sharing.ofVals_sum (n := base.length) (w := ((lagrange (points base) (j.val + 1 : ℕ))[·]!)) (u := fun m => rows[base[m]! - 1]!)
    (b := a + (36 * v.val + 9 * c.val)) fun k hk => ?_]
  · rw [Finset.sum_congr rfl fun m hm => by rw [Sharing.toF_lagrange nd _ (Finset.mem_range.1 hm)],
      ← Sharing.sum_places nd fun i => Locks.lag (fun i : ℕ => (i : F)) base.toFinset i (j.val + 1 : ℕ) * r' i, eB, Finset.sum_image inj.injOn]
    refine Finset.sum_congr rfl fun b hb => ?_
    congr 1
    · rw [Locks.lag, Locks.lag, ← Finset.image_erase inj, Finset.prod_image inj.injOn]
      simp only [x_eq]
    · rw [← ofVals_rowVals ok (r b) v c]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      rw [Nat.add_sub_cancel, add_assoc a, h b hb _ (by omega)]
  · rw [blend_get _ _ _ (by omega), lagrange_length, Sharing.points_length]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm := Finset.mem_range.1 hm
    rw [rowsAt, getElem!_pos (base.map _) m (by simpa using hm), List.getElem_map, getElem!_pos base m hm, add_assoc a]
/-- The model's base is the head of the list of counted dealers. -/
theorem mem_base {d : Dealing.Deal Y.G} {counted : List ℕ} (hr : Y.s.Rising counted) (hd : ∀ i : Party Y, i ∈ d.counted ↔ i.val + 1 ∈ counted)
    (i : Party Y) : i ∈ d.base ↔ i.val + 1 ∈ counted.take Y.s.t := by
  have nd : counted.Nodup := hr.1.imp Nat.ne_of_lt
  rw [Dealing.Deal.base, Finset.mem_filter, hd]
  by_cases hi : i.val + 1 ∈ counted
  · obtain ⟨m, hm, e⟩ := List.getElem_of_mem hi
    have c : (d.counted.filter (· < i)).card = m := by
      rw [← Finset.card_range m]
      refine (Finset.card_bij (fun (k : ℕ) hk => (⟨counted[k]'((Finset.mem_range.1 hk).trans hm) - 1, ?_⟩ : Party Y)) ?_ ?_ ?_).symm
      · have := hr.2 _ (List.getElem_mem ((Finset.mem_range.1 hk).trans hm)); omega
      · intro k hk
        have hk := Finset.mem_range.1 hk
        have h1 := hr.2 _ (List.getElem_mem (hk.trans hm))
        have h2 := List.pairwise_iff_getElem.1 hr.1 k m (hk.trans hm) hm hk
        refine Finset.mem_filter.2 ⟨(hd _).2 ?_, Fin.lt_def.2 (by dsimp only; omega)⟩
        dsimp only
        rw [Nat.sub_add_cancel h1.1]; exact List.getElem_mem _
      · intro k hk k' hk' e'
        have h1 := hr.2 _ (List.getElem_mem ((Finset.mem_range.1 hk).trans hm))
        have h2 := hr.2 _ (List.getElem_mem ((Finset.mem_range.1 hk').trans hm))
        have := congrArg Fin.val e'
        dsimp only at this
        exact nd.getElem_inj_iff.1 (by omega)
      · intro b hb
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
        obtain ⟨k, hk, e'⟩ := List.getElem_of_mem ((hd b).1 h1)
        have h2 := Fin.lt_def.1 h2
        have : k < m := by
          by_contra c
          rcases (Nat.le_of_not_lt c).eq_or_lt with rfl | c
          · omega
          · have := List.pairwise_iff_getElem.1 hr.1 m k hm hk c; omega
        exact ⟨k, Finset.mem_range.2 this, Fin.ext (by dsimp only; omega)⟩
    rw [c, ← e, and_iff_right (List.getElem_mem hm), List.mem_take_iff_getElem]
    constructor
    · intro h; exact ⟨m, lt_min h hm, rfl⟩
    · rintro ⟨k, hk, e'⟩
      have := nd.getElem_inj_iff.1 e'
      exact this ▸ (lt_min_iff.1 hk).1
  · exact ⟨fun h => absurd h.1 hi, fun h => absurd (List.mem_of_mem_take h) hi⟩
theorem base_iff {d : Dealing.Deal Y.G} {counted : List ℕ} (hr : Y.s.Rising counted) (hd : ∀ i : Party Y, i ∈ d.counted ↔ i.val + 1 ∈ counted)
    (i : ℕ) : i ∈ counted.take Y.s.t ↔ ∃ b ∈ d.base, b.val + 1 = i := by
  refine ⟨fun h => ?_, fun ⟨b, hb, e⟩ => e ▸ (mem_base hr hd b).1 hb⟩
  have := hr.2 _ (List.mem_of_mem_take h)
  exact ⟨(⟨i - 1, show i - 1 < Y.s.n by omega⟩ : Party Y), (mem_base hr hd _).2 (by dsimp only; rwa [Nat.sub_add_cancel this.1]), by dsimp only; omega⟩
/-- The points of the rows in a low row. -/
theorem lowOf_rows (h : Dealing.Holding Y.G) (m : Masks Y) {g : Group} (hg : g.s = Y.s) {k : ℕ} (hk : k < 36 * Y.G.V) :
    (lowOf h m)[Y.shape.locksAt g + k]! = (rowVals h.rows)[k]! := by
  have l1 : ∀ v : Lot Y → Fin 17 → Fq, (flat v).length = 17 * Y.lots := fun v => flatten_length _ fun _ => List.length_ofFn
  have l2 : Y.shape.keyLots ≤ Y.lots := by unfold Setting.lots Shape.lots; omega
  have l3 : Y.shape.locksAt g = 17 * Y.lots + 17 * Y.shape.keyLots + 17 := by
    simp only [Shape.locksAt, Shape.masterAt, Shape.openingsAt, Setting.lots, Shape.lots, Shape.kept, hg, Setting.group]
  have l4 : (flat h.seed ++ (flat h.op).take (17 * Y.shape.keyLots) ++ List.ofFn h.master).length = Y.shape.locksAt g := by
    simp only [List.length_append, l1, List.length_take, List.length_ofFn, l3]; omega
  rw [lowOf, append_get!, if_pos (by rw [List.length_append, l4, rowVals_length]; omega), append_get!, if_neg (by omega), l4, Nat.add_sub_cancel_left]

end Refine.Freshet.Whole.Columns
