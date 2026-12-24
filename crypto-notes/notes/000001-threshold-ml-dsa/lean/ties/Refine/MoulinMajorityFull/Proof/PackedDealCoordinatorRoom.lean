import Refine.MoulinMajorityFull.Proof.PackedDealForm
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext]

def formCounts (form : alloc.vec.Vec wire.Vector) : List ℕ := form.val.map (·.count.val)

omit X in
theorem room_inner_spec (form : alloc.vec.Vec wire.Vector) (h4 : form.val.length = 4) (base : List ℕ)
    (hmax : ∀ v < 4, base.getD v 0 + (formCounts form).getD v 0 ≤ Usize.max)
    (it : core.ops.range.Range Usize) (he : it.end.val = 4) (hs : it.start.val ≤ 4) (counts : Array Usize 4#usize)
    (hc : counts.val.map (·.val) = (List.range 4).map fun v =>
      base.getD v 0 + if v < it.start.val then (formCounts form).getD v 0 else 0) :
    packed.deal.Decoded.room_loop0_loop0 it counts form ⦃ r => r.val.map (·.val) =
      (List.range 4).map fun v => base.getD v 0 + (formCounts form).getD v 0 ⦄ := by
  unfold packed.deal.Decoded.room_loop0_loop0
  refine loop.spec_decr_nat (fun x => 4 - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end = it.end ∧ x.2.val.map (·.val) = (List.range 4).map fun v =>
      base.getD v 0 + if v < x.1.start.val then (formCounts form).getD v 0 else 0) _ _ _ ?_ ⟨hs, rfl, hc⟩
  rintro ⟨it', cs⟩ ⟨a1, a2, a3⟩
  unfold packed.deal.Decoded.room_loop0_loop0.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨x, it'', hx, hs', he'⟩
    subst hx
    simp only []
    have hv : it'.start.val < 4 := by rw [a2, he] at hlt; exact hlt
    have hcl : cs.val.length = 4 := by
      have h := congrArg List.length a3; rw [List.length_map, List.length_map, List.length_range] at h; exact h
    step as ⟨w, hw⟩
    step with Array.index_usize_spec cs it'.start (by simp [hcl, hv]) as ⟨i, hi⟩
    have hiv : i.val = base.getD it'.start.val 0 := by
      have := congrArg (fun l => l[it'.start.val]?) a3
      simp only [List.getElem?_map, List.getElem?_range hv, Option.map_some, lt_irrefl, if_false, add_zero] at this
      rw [hi]; rw [List.getElem?_eq_getElem (by rw [hcl]; exact hv)] at this; simpa using this
    have hwv : w.count.val = (formCounts form).getD it'.start.val 0 := by
      rw [hw]; simp [formCounts, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h4]; exact hv)]
    have hm := hmax it'.start.val hv
    step as ⟨i1, hi1⟩
    step with Array.update_spec cs it'.start i1 (by simp [hcl, hv]) as ⟨a, ha⟩
    refine ⟨by omega, by rw [he', a2], ?_, by omega⟩
    rw [ha]
    apply List.ext_getElem
    · simp [hcl]
    · intro n h1 h2
      simp only [List.length_map, List.length_range] at h2
      simp only [List.getElem_map, List.getElem_range, Array.set_val_eq, List.getElem_set]
      rw [hs']
      by_cases hn : n = it'.start.val
      · subst hn; simp [hi1, hiv, hwv]
      · rw [if_neg (Ne.symm hn)]
        have := congrArg (fun l => l[n]?) a3
        simp only [List.getElem?_map, List.getElem?_range h2, Option.map_some] at this
        rw [List.getElem?_eq_getElem (by rw [hcl]; exact h2)] at this
        simp only [Option.map_some, Option.some.injEq] at this
        rw [this]
        congr 1
        by_cases h3 : n < it'.start.val
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨x, it'', hx, hr'⟩
    subst hx
    simp only [spec_ok]
    rw [a3]
    have : it'.start.val = 4 := by rw [a2, he] at hlt; omega
    apply List.map_congr_left
    intro v hv
    rw [List.mem_range] at hv
    rw [this, if_pos hv]

def packCounts {G : Setup} (t : MoulinMajority.Task G) (i : Party G) : List ℕ := (packing t i 2 {}).map (·.1.2)
def countsUpTo {G : Setup} (t : MoulinMajority.Task G) (p : ℕ) : List ℕ :=
  (List.range 4).map fun v => ((t.partyList.take p).map fun i => (packCounts t i).getD v 0).sum

omit X in
theorem packCounts_le {G : Setup} {t : MoulinMajority.Task G} (ht : Ok t) (i : Party G) (v : ℕ) : (packCounts t i).getD v 0 ≤ 2 ^ 34 := by
  have hb := bounds ht
  have hcn := counts_le ht
  have pl (c : ℕ) (hc : c ≤ 2 ^ 26) (y1 y2 : Bool) : (toldAt t i (y1, y2, c)).length ≤ 128 * 2 ^ 26 :=
    (toldAt_len_le ht i _).trans (Nat.mul_le_mul_left _ ((per_le_self _ _ hb.1).trans hc))
  have h3 : (t.slots - 1) * coverDealings t ≤ 62 * 2 ^ 21 := Nat.mul_le_mul (by have := hb.2.2.2.2.2.1; omega) (coverings_le ht)
  unfold packCounts
  rw [show (packing t i 2 {}).map (·.1.2) = ((packing t i 2 {}).map (·.1)).map (·.2) by simp [List.map_map], packing_two_forms]
  have := pl _ hcn.1 false false; have := pl _ hcn.2.1 true false; have := pl _ hcn.2.2.1 true true
  rcases v with _ | _ | _ | _ | v <;> simp <;> omega

omit X in
theorem countsUpTo_le {G : Setup} {t : MoulinMajority.Task G} (ht : Ok t) (p v : ℕ) :
    (countsUpTo t p).getD v 0 ≤ 2 ^ 41 := by
  unfold countsUpTo
  by_cases hv : v < 4
  · rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]
    have hl : (t.partyList.take p).length ≤ 128 := by
      have := (bounds ht).2.2.1; simp only [List.length_take, Task.partyList, Finset.length_sort]; omega
    calc ((t.partyList.take p).map fun i => (packCounts t i).getD v 0).sum
        ≤ ((t.partyList.take p).map fun _ => 2 ^ 34).sum := List.sum_le_sum fun i _ => packCounts_le ht i v
      _ = (t.partyList.take p).length * 2 ^ 34 := by simp
      _ ≤ 2 ^ 41 := by omega
  · rw [List.getD_eq_default _ _ (by simpa using hv)]; omega

omit X in
theorem countsUpTo_succ {G : Setup} (t : MoulinMajority.Task G) {p : ℕ} (hp : p < t.partyList.length) :
    countsUpTo t (p + 1) = (List.range 4).map fun v => (countsUpTo t p).getD v 0 + (packCounts t (t.partyList[p])).getD v 0 := by
  unfold countsUpTo
  apply List.map_congr_left
  intro v hv
  rw [List.mem_range] at hv
  rw [List.take_succ_eq_append_getElem hp, List.map_append, List.sum_append,
    List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]
  simp

omit X in
theorem vecsAre_counts : ∀ {l : List wire.Vector} {f : List (Bool × ℕ)}, List.Forall₂ VecIs l f → l.map (·.count.val) = f.map (·.2)
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [List.map_cons, h.1, vecsAre_counts t]

theorem room_outer_spec (hw64 : System.Platform.numBits = 64) {G : Setup} {t : MoulinMajority.Task G} (ht : Ok t)
    {x : packed.deal.PackedDeals} (hx : DealsIs x t) (it : core.ops.range.Range Usize)
    (he : it.end.val = t.partyList.length) (hs : it.start.val ≤ it.end.val) (counts : Array Usize 4#usize)
    (hc : counts.val.map (·.val) = countsUpTo t it.start.val) :
    packed.deal.Decoded.room_loop0 it x.parties x.plain x.kept x.kept_q x.covers x.k x.width x.mixing x.tied x.cx x.signs
      x.attempts counts ⦃ r => r.val.map (·.val) = countsUpTo t t.partyList.length ⦄ := by
  have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw64]
  have hsl : x.parties.val.length = t.partyList.length := by
    have := congrArg List.length hx.parties; simpa [sPts, holders, Task.partyList] using this
  unfold packed.deal.Decoded.room_loop0
  refine loop.spec_decr_nat (fun y => t.partyList.length - y.1.start.val)
    (fun y => y.1.start.val ≤ t.partyList.length ∧ y.1.end = it.end ∧ y.2.val.map (·.val) = countsUpTo t y.1.start.val)
    _ _ _ ?_ ⟨show it.start.val ≤ t.partyList.length by omega, rfl, hc⟩
  rintro ⟨it', cs⟩ ⟨a1, a2, a3⟩
  unfold packed.deal.Decoded.room_loop0.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨y, it'', hy, hs', he'⟩
    subst hy
    simp only []
    have hp : it'.start.val < t.partyList.length := by rw [a2, he] at hlt; exact hlt
    step as ⟨s8, hs8⟩
    have hseat : s8.val = G.point (t.partyList[it'.start.val]) := by
      have e := congrArg (fun l => l[it'.start.val]?) hx.parties
      simp only [List.getElem?_map, sPts] at e
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simpa [holders, Task.partyList] using hp)] at e
      simp only [Option.map_some, Option.some.injEq] at e
      rw [hs8, e]; rfl
    have hmem : t.partyList[it'.start.val] ∈ t.parties := by
      exact (Finset.mem_sort _).1 (List.getElem_mem hp)
    step with entries_form_spec ht (x := { x with }) hx hmem s8 hseat as ⟨form, hform⟩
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
    step with hin as ⟨r, hr⟩
    refine ⟨by omega, by rw [he', a2], ?_, by omega⟩
    rw [hr, hs', countsUpTo_succ t hp, hfc]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨y, it'', hy, hr'⟩
    subst hy
    simp only [spec_ok]
    rw [a3, show it'.start.val = t.partyList.length by rw [a2, he] at hlt; omega]
end Refine.MoulinMajorityFull.Packed
