import Refine.MoulinMajorityFull.Proof.PackedSumsCover
import Refine.MoulinMajorityFull.Proof.PackedSumsCover4
import Refine.MoulinMajorityFull.Proof.PackedSumsNewSpec
import Refine.MoulinMajorityFull.Proof.PackedSumsWeights
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset
variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit X in
theorem map_range_getD {β : Type} (l : List ℕ) (G : ℕ → β) : (List.range l.length).map (fun a => G (l.getD a 0)) = l.map G := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < l.length by simpa using h1)]

omit X in
theorem sum_mineN {K : Type} [AddCommMonoid K] (n part parts : ℕ) (f : ℕ → K) :
    ((mineN n part parts).map f).sum = ∑ i ∈ (range n).filter (· % parts = part), f i := by
  have hn : (mineN n part parts).Nodup := (List.nodup_range).filter _
  rw [← List.sum_toFinset f hn]
  congr 1
  ext i; simp [mineN]

theorem cover_sums_part_proof (hw64 : System.Platform.numBits = 64) (L : Laws I m) (dealers : Slice U8)
    (width count slots : Usize) (told_all : Slice F) (part parts : Usize)
    (hf : Fits (dealers.val.map (·.val)) (dealers.val.map (·.val)) width.val count.val) (hne : dealers.val ≠ [])
    (hw : 0 < width.val) (hc0 : 0 < count.val) (hk : 2 ≤ slots.val) (hks : slots.val ≤ 64) (hp : part.val < parts.val)
    (hg : ∀ x ∈ told_all.val, L.good x)
    (hl : dealers.val.length * ((slots.val - 1) * dealingsN width.val count.val) ≤ told_all.val.length) :
    packed.sums.cover_sums_part I dealers width count slots told_all part parts ⦃ v =>
      let D := dealingsN width.val count.val; let ds := dealers.val.map (·.val); let k := slots.val
      (∀ x ∈ v.val, L.good x) ∧ v.val.length = k * count.val ∧
      ∀ n < k * count.val, (v.val.map L.val).getD n 0 = if n % k = 0 then 0 else
        ∑ i ∈ (range ds.length).filter (· % parts.val = part.val), ((ds.getD i 0 : ZMod m) ^ (n / k % width.val)) *
          (told_all.val.map L.val).getD ((k - 1) * D * i + (k - 1) * (n / k / width.val) + n % k - 1) 0 ⦄ := by
  have hmx := usize64 hw64
  have hsm := hf.small
  simp only [List.length_map] at hsm
  have hd0 : 0 < dealers.val.length := List.length_pos_of_ne_nil hne
  have hD : dealingsN width.val count.val ≤ count.val + width.val := by
    unfold dealingsN; simp only [show width.val ≠ 0 by omega, if_false, ceilDiv]
    exact (Nat.div_le_self _ _).trans (by omega)
  have hDw : count.val ≤ dealingsN width.val count.val * width.val := by
    unfold dealingsN; simp only [show width.val ≠ 0 by omega, if_false, ceilDiv]
    have := Nat.lt_mul_div_succ (count.val + width.val - 1) hw
    rw [Nat.mul_succ] at this; rw [Nat.mul_comm]; omega
  unfold packed.sums.cover_sums_part
  step with cs_mine_spec (Slice.len dealers) part parts (by omega) as ⟨mine, hmine⟩
  have hlen_d : (Slice.len dealers).val = dealers.val.length := by simp
  have hmine' : ∀ i ∈ mine.val, i.val < dealers.val.length := by
    intro i hi
    have : i.val ∈ mine.val.map (·.val) := List.mem_map_of_mem hi
    rw [hmine, hlen_d] at this
    simp [mineN] at this; exact this.1
  have hml : mine.val.length ≤ dealers.val.length := by
    have := congrArg List.length hmine; simp [mineN, hlen_d] at this
    rw [this]; exact (List.length_filter_le _ _).trans (by simp)
  step as ⟨i3, hi3⟩
  step with layout_new_proof hw64 dealers dealers i3 width count hf hw (by rw [hi3, hlen_d]; omega) hne as ⟨lay, hlay⟩
  step with layout_dealings_spec hlay as ⟨D, hDv⟩
  step as ⟨i4, hi4⟩
  step as ⟨per, hper⟩
  · rw [hi4, hDv]; rw [hmx]; have : (slots.val - 1) * dealingsN width.val count.val ≤ 64 * (2 ^ 26 + 128) := by
      have := hsm.2.2.1; gcongr <;> omega
    omega
  have hDv' : D.val = dealingsN width.val count.val := hDv
  step with layout_output_weights_proof L hlay as ⟨all, hall1, hall2⟩
  step with cs_weights_spec L (dealers.val.map (·.val)) mine (by simpa using hmine') all width hall1 hall2 as ⟨weights, hwg, hwv⟩
  step as ⟨i5, hi5⟩
  obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists L.zero
  simp only [et, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ t i5 (L.clone t) as ⟨out, hout, houtl⟩
  have hDm : D.val * mine.val.length ≤ (2 ^ 26 + 128) * 128 := Nat.mul_le_mul (by rw [hDv']; omega) (by omega)
  step as ⟨i7, hi7⟩
  step with alloc.vec.from_elem_spec _ t i7 (L.clone t) as ⟨rows, hrows, hrowsl⟩
  step with alloc.vec.from_elem_spec _ t count (L.clone t) as ⟨summed, hsum, hsuml⟩
  have hD0 : 0 < D.val := by
    rw [hDv']; unfold dealingsN; simp only [show width.val ≠ 0 by omega, if_false, ceilDiv]
    exact Nat.div_pos (by omega) hw
  have htl : ∀ i ∈ mine.val, (slots.val - 1) * D.val * (i.val + 1) ≤ told_all.val.length := by
    intro i hi
    have h1 : i.val + 1 ≤ dealers.val.length := hmine' i hi
    calc (slots.val - 1) * D.val * (i.val + 1) ≤ (slots.val - 1) * D.val * dealers.val.length := Nat.mul_le_mul_left _ h1
      _ = dealers.val.length * ((slots.val - 1) * dealingsN width.val count.val) := by rw [hDv']; ring
      _ ≤ told_all.val.length := hl
  have hgood : ∀ (n : Usize) (v : alloc.vec.Vec F), v.val = List.replicate n.val t → Goods L v.val := by
    intro n v hv x hx; rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; exact ht1
  have hzero : ∀ (n : Usize) (v : alloc.vec.Vec F), v.val = List.replicate n.val t →
      v.val.map L.val = (List.range n.val).map (fun _ => (0 : ZMod m)) := by
    intro n v hv; rw [hv]; apply List.ext_getElem <;> simp [ht2]
  step with cs_slots_spec hw64 L width count slots told_all mine D per weights (dealers.val.map (·.val))
    hD0 hk (by rw [hper, hi4]) ⟨by omega, by rw [hDv']; omega, by omega⟩ htl hg hw hsm.2.1 (by rw [hDv']; exact hDw)
    (by have : slots.val * count.val ≤ 64 * 2 ^ 26 := Nat.mul_le_mul hks hsm.2.2.1; omega)
    hwg (by simpa using hwv) out rows summed (hgood _ _ hout) (by rw [hzero _ _ hout, hi5]) (hgood _ _ hrows)
    (by rw [hrows, hi7]; simp) (hgood _ _ hsum) (by rw [hsum]; simp) as ⟨v, hv1, hv2⟩
  have hvl : v.val.length = slots.val * count.val := by have := congrArg List.length hv2; simpa using this
  refine ⟨hv1, hvl, fun n hn => ?_⟩
  rw [hv2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn]
  simp only [Option.map_some, Option.getD_some]
  split_ifs with h0
  · rfl
  · unfold csV toldCS
    rw [map_range_getD (mine.val.map (·.val)) (fun i => (((dealers.val.map (·.val)).map (fun i : ℕ => (i : ZMod m))).getD i 0 ^
      (n / slots.val % width.val) * (told_all.val.map L.val).getD ((slots.val - 1) * D.val * i + (slots.val - 1) * (n / slots.val / width.val) + n % slots.val - 1) 0)),
      hmine, hlen_d, sum_mineN, hDv']
    simp only [List.map_map, List.length_map, Function.comp_def]
end Refine.MoulinMajorityFull.Packed
