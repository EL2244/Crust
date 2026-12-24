import Refine.MoulinMajorityFull.Proof.DealList
import Refine.MoulinMajorityFull.Proof.PackedSumsCover3
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem cs_slots_spec (hw64 : System.Platform.numBits = 64) (L : Laws I m) (width count slots : Usize) (told : Slice F)
    (mine : alloc.vec.Vec Usize) (D per : Usize) (weights : alloc.vec.Vec (alloc.vec.Vec F)) (ds : List ℕ)
    (hD0 : 0 < D.val) (hk : 2 ≤ slots.val) (hper : per.val = (slots.val - 1) * D.val)
    (hsm : slots.val ≤ 2 ^ 20 ∧ D.val ≤ 2 ^ 30 ∧ mine.val.length ≤ 2 ^ 8)
    (htl : ∀ i ∈ mine.val, (slots.val - 1) * D.val * (i.val + 1) ≤ told.val.length) (hg : ∀ x ∈ told.val, L.good x)
    (hwd : 0 < width.val) (hwd2 : width.val ≤ 128) (hDc : count.val ≤ D.val * width.val) (hkc : slots.val * count.val ≤ 2 ^ 40)
    (hwg : ∀ v ∈ weights.val, Goods L v.val)
    (hwv : weights.val.map (fun v => v.val.map L.val) =
      (List.range width.val).map (fun r => mine.val.map (fun i => ((ds.getD i.val 0 : ℕ) : ZMod m) ^ r)))
    (out rows summed : alloc.vec.Vec F) (ho1 : Goods L out.val)
    (ho2 : out.val.map L.val = (List.range (slots.val * count.val)).map (fun _ => 0))
    (hr1 : Goods L rows.val) (hrl : rows.val.length = D.val * mine.val.length)
    (hs1 : Goods L summed.val) (hsl : summed.val.length = count.val) :
    packed.sums.cover_sums_part_loop2 I { start := 1#usize, «end» := slots } width count slots told mine D per weights
      out rows summed ⦃ out' => Goods L out'.val ∧ out'.val.map L.val = (List.range (slots.val * count.val)).map (fun x =>
        if x % slots.val = 0 then 0 else csV (ds.map (fun i : ℕ => (i : ZMod m))) (mine.val.map (·.val)) (told.val.map L.val)
          slots.val D.val width.val x) ⦄ := by
  have hmx := usize64 hw64
  set dsv := ds.map (fun i : ℕ => (i : ZMod m)) with hdsv
  set mineL := mine.val.map (·.val) with hmineL
  set TL := told.val.map L.val with hTL
  unfold packed.sums.cover_sums_part_loop2
  refine span_loop _ (fun p (st : alloc.vec.Vec F × alloc.vec.Vec F × alloc.vec.Vec F) => 1 ≤ p ∧ Goods L st.1.val ∧
    st.1.val.map L.val = (List.range (slots.val * count.val)).map (fun x =>
      if 1 ≤ x % slots.val ∧ x % slots.val < p then csV dsv mineL TL slots.val D.val width.val x else 0) ∧
    Goods L st.2.1.val ∧ st.2.1.val.length = D.val * mine.val.length ∧ Goods L st.2.2.val ∧ st.2.2.val.length = count.val)
    _ _ _ (out, rows, summed) (by scalar_tac) ⟨le_rfl, ho1, ?_, hr1, hrl, hs1, hsl⟩ ?_ ?_
  · rw [ho2]; congr 1; funext x; rw [if_neg (by have : (1#usize).val = 1 := rfl; omega)]
  · rintro s it it' ⟨o, rs, sm⟩ hs en ⟨a0, a1, a2, a3, a4, a5, a6⟩
    simp only [packed.sums.cover_sums_part_loop2.body, en, bind_tc_ok]
    step with cs_middle_spec hw64 L slots told mine D per s hD0 hk a0 hs hper hsm htl hg rs a3 a4 as ⟨rows1, hR1, hR2⟩
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    have hr1l : rows1.val.length = D.val * mine.val.length := by have := congrArg List.length hR2; simpa using this
    have hwl : weights.val.length = width.val := by have := congrArg List.length hwv; simpa using this
    have hq : rows1.val.length / D.val = mine.val.length := by rw [hr1l, Nat.mul_div_cancel_left _ hD0]
    step with points_mix_spec L (alloc.vec.Vec.deref rows1) D (alloc.vec.Vec.deref weights) sm.slice
      (Array.make 2#usize [width, 1#usize]) (by rw [Check.deref_val]; exact hR1) (by rw [Check.deref_val]; exact hwg) a5
      (by rw [Check.deref_val, hq]; omega) (by rw [Check.deref_val, hq, hmx]; omega)
      (by
        intro g hg r hr
        simp only [Check.deref_val, hwl] at hr
        have : (Array.make 2#usize [width, 1#usize]).val = [width, 1#usize] := rfl
        simp only [this, List.getElem!_cons_zero, List.getElem!_cons_succ]
        have : width.val * g ≤ 128 * 2 ^ 30 := Nat.mul_le_mul hwd2 (by have := hsm.2.1; omega)
        have h1 : (1#usize).val = 1 := rfl
        rw [h1, hmx]; omega) as ⟨s4, hs4l, hs4g, hs4v⟩
    have hs4l' : s4.val.length = count.val := by rw [hs4l]; exact a6
    step with cs_out_spec hw64 L slots count s (by omega) hs hkc ({ slice := s4 } : alloc.vec.Vec F) hs4l' hs4g _ o a1 a2
      as ⟨out1, hO1, hO2⟩
    refine ⟨_, rfl, by omega, hO1, ?_, hR1, hr1l, hs4g, hs4l'⟩
    rw [hO2]
    apply List.map_congr_left
    intro x hx
    rw [List.mem_range] at hx
    have hk0 : 0 < slots.val := by omega
    by_cases hxs : x % slots.val = s.val
    · rw [if_pos hxs, if_pos ⟨by omega, by omega⟩]
      set n := x / slots.val with hn
      have hnc : n < count.val := by rw [hn, Nat.div_lt_iff_lt_mul hk0, Nat.mul_comm]; exact hx
      have hnw : n / width.val < D.val := by rw [Nat.div_lt_iff_lt_mul hwd]; omega
      have hrw : n % width.val < width.val := Nat.mod_lt _ hwd
      have hpos : width.val * (n / width.val) + 1 * (n % width.val) = n := by rw [Nat.one_mul]; exact Nat.div_add_mod n width.val
      have e0 : ∀ h, ((Array.make 2#usize [width, 1#usize] h).val[0]!).val = width.val := fun _ => rfl
      have e1 : ∀ h, ((Array.make 2#usize [width, 1#usize] h).val[1]!).val = 1 := fun _ => rfl
      simp only [e0, e1, Check.deref_val] at hs4v
      have hsm' : (sm.slice.val.map L.val).length = count.val := by simp; exact a6
      have key := mixL_getD_at (rows1.val.map L.val) D.val (weights.val.map fun w => w.val.map L.val) (sm.slice.val.map L.val)
        width.val 1 (by simpa [hwl] using mixApart_points D.val width.val) hnw (by simpa [hwl] using hrw)
        (by rw [hsm', hpos]; exact hnc)
      rw [hpos] at key
      show (s4.val.map L.val).getD n 0 = _
      rw [hs4v, key, hR2, colL_range _ _ _ hD0 (by omega)]
      have hws : (weights.val.map fun w => w.val.map L.val).getD (n % width.val) [] =
          (List.range mine.val.length).map (fun a => ((ds.getD (mine.val.getD a 0#usize).val 0 : ℕ) : ZMod m) ^ (n % width.val)) := by
        rw [hwv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hrw]
        simp only [Option.map_some, Option.getD_some]
        apply List.ext_getElem
        · simp
        · intro a h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < mine.val.length by simpa using h1)]
      rw [hws, weighL_range]
      unfold csV
      rw [hxs]
      simp only [hmineL, hdsv, hTL, List.length_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [List.mem_range] at ha
      have hm1 : (mine.val.map (·.val)).getD a 0 = (mine.val.getD a 0#usize).val := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
      have hd1 : ∀ i, (ds.map (fun i : ℕ => (i : ZMod m))).getD i 0 = ((ds.getD i 0 : ℕ) : ZMod m) := by
        intro i; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases ds[i]? <;> simp
      rw [hm1, hd1]
    · have e : (1 ≤ x % slots.val ∧ x % slots.val < s.val + 1) ↔ (1 ≤ x % slots.val ∧ x % slots.val < s.val) := by omega
      rw [if_neg hxs]; simp only [e]; rfl
  · rintro it it' ⟨o, rs, sm⟩ en ⟨a0, a1, a2, a3, a4, a5, a6⟩
    simp only [packed.sums.cover_sums_part_loop2.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a1, ?_⟩
    rw [a2]; apply List.map_congr_left; intro x hx
    have : x % slots.val < slots.val := Nat.mod_lt _ (by omega)
    by_cases h0 : x % slots.val = 0
    · simp [h0]
    · have : 1 ≤ x % slots.val := Nat.one_le_iff_ne_zero.2 h0
      simp [h0, this, Nat.mod_lt _ (show 0 < slots.val by omega)]
end Refine.MoulinMajorityFull.Packed
