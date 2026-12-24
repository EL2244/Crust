import Refine.RangeKeys.Proof.Honest.Greets
/-! # The order of the dealers and the places of key and nonce in an honest run -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Aeneas.Std Common Rust Spec Bridge Classical
variable {R : Run}

theorem order_perm (R : Run) : R.order.Perm R.S := shuffled_perm _ _ le_rfl
theorem makers_facts (h : R.Fair) : R.makers.length = R.g.f + 1 ∧ R.g.Rising R.makers ∧ ∀ i ∈ R.makers, i ∈ R.S := by
  have p := order_perm R
  have sub : ∀ i ∈ R.order.take (R.g.f + 1), i ∈ R.S := fun i hi => p.subset (List.mem_of_mem_take hi)
  have nd : (R.order.take (R.g.f + 1)).Nodup := (p.nodup_iff.2 (rising_nodup h.rising)).sublist (List.take_sublist ..)
  have q : R.makers.Perm (R.order.take (R.g.f + 1)) :=
    (List.perm_ext_iff_of_nodup ((rising_nodup (parties_rising R.g)).filter _) nd).2 fun i => by
      rw [List.mem_filter, decide_eq_true_iff]
      exact ⟨fun c => c.2, fun c => ⟨rising_mem h.rising (sub i c), c⟩⟩
  have := h.sizes.1
  exact ⟨by rw [q.length_eq, List.length_take, p.length_eq]; omega,
    ⟨(parties_rising R.g).1.filter _, fun i hi => (parties_rising R.g).2 i (List.mem_of_mem_filter hi)⟩,
    fun i hi => sub i (q.subset hi)⟩

theorem lays (h : R.Fair) : R.Lays := by
  have p := order_perm R
  have mk := makers_facts h
  have no : R.layout.nonces = R.sh.usable R.g R.S.length := congrArg (R.sh.usable R.g) p.length_eq
  have ok : R.layout.Ok R.g := layout_ok h.ok h.fits _ _
  have hv : R.v < R.layout.nonces := no ▸ h.index
  have key : ∀ e ∈ R.keyPlaces, e.1 ∈ R.S ∧ e.2 < R.sh.keyLots := fun e he => by
    rw [Run.keyPlaces, List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map] at he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact ⟨mk.2.2 i hi, (sort_facts h.ok h.fits _ i).1⟩
  have nonce : ∀ e ∈ R.places, e.1 ∈ R.S ∧ R.sh.keyLots ≤ e.2 ∧ e.2 < R.sh.lots R.g := fun e he => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    obtain ⟨a, k, hk, b⟩ := place_mem ok hv (show j < R.layout.width from List.mem_range.1 hj)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
    exact ⟨p.subset a, (sort_facts h.ok h.fits _ i).2.2.2.2.2.1 _ b⟩
  refine ⟨p, mk, ⟨no, rfl, by have := ok.2.2.1; omega⟩, ⟨⟨?_, fun e he => ⟨(key e he).1, ?_⟩⟩, fun e he => (key e he).2⟩,
    ⟨⟨?_, fun e he => ⟨(nonce e he).1, (nonce e he).2.2⟩⟩, fun e he => (nonce e he).2.1⟩, ?_⟩
  · rw [Run.keyPlaces, List.length_zip, List.length_map, min_self, mk.1]
  · have := (key e he).2
    unfold Shape.lots; omega
  · rw [Run.places, Layout.lots, List.length_map, List.length_range]
  · rw [Run.marks, cut_flatMap (fun _ _ => short_len ..) (by rwa [List.length_range]), range_self hv]

end Refine.RangeKeys.Honest
