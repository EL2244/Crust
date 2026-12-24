import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorRoom
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem decode_inner_eq (it : core.ops.range.Range Usize) (s : Array Usize 4#usize) (f : alloc.vec.Vec wire.Vector) :
    packed.deal.decode_entry_loop0_loop0 it s f = packed.deal.Decoded.room_loop0_loop0 it s f := by
  unfold packed.deal.decode_entry_loop0_loop0 packed.deal.Decoded.room_loop0_loop0
  rfl

theorem decode_outer_spec (hw64 : System.Platform.numBits = 64) {G : Setup} {t : MoulinMajority.Task G} (ht : Ok t)
    {x : packed.deal.PackedDeals} (hx : DealsIs x t) (it : core.ops.range.Range Usize)
    (he : it.end.val ≤ t.partyList.length) (hs : it.start.val ≤ it.end.val) (starts : Array Usize 4#usize)
    (hc : starts.val.map (·.val) = countsUpTo t it.start.val) :
    packed.deal.decode_entry_loop0 it x starts ⦃ r => r.1 = x ∧ r.2.val.map (·.val) = countsUpTo t it.end.val ⦄ := by
  have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw64]
  have hsl : x.parties.val.length = t.partyList.length := by
    have := congrArg List.length hx.parties; simpa [sPts, holders, Task.partyList] using this
  unfold packed.deal.decode_entry_loop0
  refine loop.spec_decr_nat (fun y => it.end.val - y.1.start.val)
    (fun y => y.1.start.val ≤ it.end.val ∧ y.1.end = it.end ∧ y.2.val.map (·.val) = countsUpTo t y.1.start.val)
    _ _ _ ?_ ⟨hs, rfl, hc⟩
  rintro ⟨it', cs⟩ ⟨a1, a2, a3⟩
  unfold packed.deal.decode_entry_loop0.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨y, it'', hy, hs', he'⟩
    subst hy
    simp only []
    have hle : it'.start.val < it.end.val := by rw [← a2]; exact hlt
    have hp : it'.start.val < t.partyList.length := by omega
    step as ⟨s8, hs8⟩
    have hseat : s8.val = G.point (t.partyList[it'.start.val]) := by
      have e := congrArg (fun l => l[it'.start.val]?) hx.parties
      simp only [List.getElem?_map, sPts] at e
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simpa [holders, Task.partyList] using hp)] at e
      simp only [Option.map_some, Option.some.injEq] at e
      rw [hs8, e]; rfl
    have hmem : t.partyList[it'.start.val] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem hp)
    step with entries_form_spec ht hx hmem s8 hseat as ⟨form, hform⟩
    have hfl : form.val.length = 4 := by
      have := hform.length_eq; rw [this, packing_two_forms]; rfl
    have hfc : formCounts form = packCounts t (t.partyList[it'.start.val]) := by
      unfold formCounts packCounts
      rw [show (packing t (t.partyList[it'.start.val]) 2 {}).map (·.1.2) =
        ((packing t (t.partyList[it'.start.val]) 2 {}).map (·.1)).map (·.2) by simp [List.map_map]]
      exact vecsAre_counts hform
    have hin := room_inner_spec form hfl (countsUpTo t it'.start.val)
      (fun v hv => by rw [hfc, hmax]; have := countsUpTo_le ht it'.start.val v; have := packCounts_le ht (t.partyList[it'.start.val]) v; omega)
      { start := 0#usize, «end» := alloc.vec.Vec.len form } (by simp [hfl]) (by simp)
      cs (by rw [a3]; unfold countsUpTo; apply List.map_congr_left; intro v hv; have hv' : v < 4 := (by simpa using hv); rw [List.getD_eq_getElem _ _ (by simpa using hv'), List.getElem_map, List.getElem_range]; simp)
    rw [decode_inner_eq]
    step with hin as ⟨r, hr⟩
    refine ⟨by omega, by rw [he', a2], ?_, by omega⟩
    rw [hr, hs', countsUpTo_succ t hp, hfc]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨y, it'', hy, hr'⟩
    subst hy
    simp only [spec_ok]
    refine ⟨trivial, ?_⟩
    have : ¬ it'.start.val < it.end.val := by rw [← a2]; exact hlt
    rw [a3, show it'.start.val = it.end.val by omega]
end Refine.MoulinMajorityFull.Packed
