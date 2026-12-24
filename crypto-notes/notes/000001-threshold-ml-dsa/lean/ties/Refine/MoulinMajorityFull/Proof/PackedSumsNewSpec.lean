import Refine.MoulinMajorityFull.Proof.PackedSumsLayout
import Refine.MoulinMajorityFull.Proof.PackedSumsNew
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

theorem getD_val (l : List U8) (k : ℕ) : (l.map (·.val)).getD k 0 = (l.getD k 0#u8).val := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

theorem mem_toldB_val (seats : List U8) (hs : seats.Nodup) (dg g : ℕ) (b a : U8) :
    a ∈ toldB seats dg g b ↔ a.val ∈ toldN (seats.map (·.val)) dg b.val g := by
  rw [← toldB_val seats hs, val_mem]

theorem cell_val (seats dealers : List U8) (hs : seats.Nodup) (dg x : ℕ) :
    cell seats dealers dg x = decide ((seats.map (·.val)).getD (x % seats.length) 0 ∈
      toldN (seats.map (·.val)) dg ((dealers.map (·.val)).getD (x / seats.length % dealers.length) 0) (x / seats.length / dealers.length)) := by
  unfold cell
  rw [decide_eq_decide, getD_val, getD_val, mem_toldB_val _ hs]

theorem tellingN_eq (seats dealers : List U8) (hs : seats.Nodup) (dg : ℕ) :
    (List.range (seats.length * dealers.length * seats.length)).map (cell seats dealers dg) =
      tellingN (dealers.map (·.val)) (seats.map (·.val)) dg := by
  unfold tellingN
  simp only [List.length_map]
  apply List.map_congr_left
  intro x _
  rw [cell_val _ _ hs]

theorem tellsF_eq (seats dealers : List U8) (hs : seats.Nodup) (dg D a b : ℕ) (ha : a < dealers.length)
    (hb : b < seats.length) :
    tellsF (cell seats dealers dg) seats.length dealers.length D a b =
      tellsN (dealers.map (·.val)) (seats.map (·.val)) dg D a b := by
  unfold tellsF tellsN
  simp only [List.length_map]
  congr 1
  apply List.map_congr_left
  intro g0 _
  have hr : 0 < seats.length := by omega
  have hd : 0 < dealers.length := by omega
  have h1 : ((dealers.length * g0 + a) * seats.length + b) % seats.length = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have h2 : ((dealers.length * g0 + a) * seats.length + b) / seats.length = dealers.length * g0 + a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hb, Nat.zero_add]
  obtain ⟨h3, h4⟩ := div_mod_of_key ha (rfl : dealers.length * g0 + a = _)
  rw [cell_val _ _ hs, h1, h2, h3, h4]
  simp only [decide_eq_true_eq]

theorem startsN_eq (seats dealers : List U8) (hs : seats.Nodup) (hr : 0 < seats.length) (dg D : ℕ) :
    (List.range ((seats.length + 1) * dealers.length)).map (startF (cell seats dealers dg) seats.length dealers.length D) =
      startsN (dealers.map (·.val)) (seats.map (·.val)) dg D := by
  unfold startsN
  simp only [List.length_map]
  apply List.map_congr_left
  intro x hx
  rw [List.mem_range] at hx
  have hi : x / (seats.length + 1) < dealers.length := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.mul_comm]; exact hx
  have hj : x % (seats.length + 1) ≤ seats.length := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))
  unfold startF totF
  congr 1
  · congr 1
    apply List.map_congr_left
    intro a ha
    rw [List.mem_range] at ha
    congr 1
    apply List.map_congr_left
    intro b hb
    rw [List.mem_range] at hb
    exact tellsF_eq _ _ hs _ _ _ _ (by omega) hb
  · congr 1
    apply List.map_congr_left
    intro b hb
    rw [List.mem_range] at hb
    exact tellsF_eq _ _ hs _ _ _ _ hi (by omega)

theorem layout_new_proof (hw64 : System.Platform.numBits = 64) (dealers seats : Slice U8) (degree width count : Usize)
    (hf : Fits (dealers.val.map (·.val)) (seats.val.map (·.val)) width.val count.val) (hw : 0 < width.val)
    (hdg : degree.val ≤ 255) (hne : seats.val ≠ []) :
    packed.sums.Layout.new dealers seats degree width count ⦃ l =>
      SumsIs l (dealers.val.map (·.val)) (seats.val.map (·.val)) degree.val width.val count.val ⦄ := by
  have hmx := usize64 hw64
  have hs : seats.val.Nodup := hf.ss_nodup.of_map _
  have hsm := hf.small
  have hss := ss_small hf
  simp only [List.length_map] at hsm hss
  have hr0 : 0 < seats.val.length := List.length_pos_of_ne_nil hne
  have hD : dealingsN width.val count.val ≤ 2 ^ 39 := by
    unfold dealingsN; simp only [show width.val ≠ 0 by omega, if_false, MoulinMajority.Check.ceilDiv]
    exact (Nat.div_le_self _ _).trans (by omega)
  have hrdr : seats.val.length * dealers.val.length * seats.val.length ≤ 128 * 128 * 128 := by
    have := hsm.1; gcongr
  have b1 : seats.val.length * dealers.val.length ≤ 128 * 128 := by have := hsm.1; gcongr
  have b2 : (seats.val.length + 1) * dealers.val.length ≤ 129 * 128 := by have := hsm.1; gcongr; omega
  have hlen_s0 : (Slice.len seats).val = seats.val.length := by simp
  have hlen_d0 : (Slice.len dealers).val = dealers.val.length := by simp
  unfold packed.sums.Layout.new
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  · rw [hi, hlen_s0, hlen_d0, hmx]; omega
  step as ⟨v2, hv2, hv2l⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hlen_s : (Slice.len seats).val = seats.val.length := by simp
  have hlen_d : (Slice.len dealers).val = dealers.val.length := by simp
  step with sums_new_outer_spec dealers seats hs degree (Slice.len dealers) (Slice.len seats) hlen_d hlen_s
    (by rw [hlen_s, hlen_d, hmx]; omega) (by rw [hmx]; omega) (by rw [hmx]; omega)
    { start := 0#usize, «end» := Slice.len seats } v2 (by simp) rfl
    (by rw [hv2, hi1, hi, hlen_s, hlen_d]; simp [List.map_const']) as ⟨v4, hv4⟩
  have hv1l : v1.val.length = (Slice.len seats).val := by rw [hlen_s, hv1]
  step with sums_starts_outer_spec hw64 degree width count (Slice.len dealers) (Slice.len seats) v v1 v4 hv1l
    (by rw [hlen_s]; exact hr0) (cell seats.val dealers.val degree.val) hv4 (by rw [hlen_s, hlen_d]; exact ⟨hss, hsm.1⟩) hD
    { start := 0#usize, «end» := Slice.len dealers } (alloc.vec.Vec.with_capacity Usize i3) 0#usize (by simp) rfl
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [totF]) as ⟨v5, hv5⟩
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · show List.map _ v.val = _; rw [hv]
  · show List.map _ v1.val = _; rw [hv1]
  · rw [hv4, hlen_s, hlen_d, tellingN_eq _ _ hs]
  · rw [hv5, hlen_s, hlen_d, startsN_eq _ _ hs hr0]
end Refine.MoulinMajorityFull.Packed
