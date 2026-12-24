import CoordinatorProg.RBase
import MoulinProg.SSealA
/-! Quorums for A and sums of tags. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

theorem sl_toNat (b : Bool) : b.toNat = bit (b = true) := by cases b <;> simp [bit]
theorem sl_len {α : Type} (l : List α) (v : α) (p : α → Bool) : ((l ++ [v]).filter p).length = (l.filter p).length + bit (p v = true) := by
  rw [List.filter_append, List.length_append]
  cases e : p v <;> simp [bit, e]
variable (H : Hd o s hd)
include H
theorem wide_spec {L : Place → Prop} (hm : m.size = 128) (M : Mk s m 0 L) (hi : i < s.S.length) :
    r_wide.Does O [i] [hd, m] fun r _ => r = bit (s.Wide (s.at i) L) := by
  obtain ⟨-, n1, -, n3, n4, -, -⟩ := H.nums
  have sh := H.size
  have bh := H.bnd
  have w := H.ok.2.2.1
  obtain ⟨X, hX⟩ : ∃ X : Nat → List Place, X = fun k => (s.S.take k).filter fun j => j = s.at i ∨ L j := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Nat → List Place, Z = fun k => (X k).filter (· ∈ inMask s.ms 16) := ⟨_, rfl⟩
  have e : s.Wide (s.at i) L ↔ rd hd 3 ≤ (X (rd hd 4)).length ∧ rd hd 1 ≤ (Z (rd hd 4)).length := by
    rw [hZ, hX]
    dsimp only
    rw [n4, List.take_length, n1, n3]
    exact Iff.rfl
  have st : ∀ k, k < s.S.length → (k = i ∨ rd m k = 1 → (X (k + 1)).length = (X k).length + 1 ∧
      (Z (k + 1)).length = (Z k).length + bit (s.at k ∈ inMask s.ms 16)) ∧
      (¬ (k = i ∨ rd m k = 1) → (X (k + 1)).length = (X k).length ∧ (Z (k + 1)).length = (Z k).length) := fun k hk => by
    have c : (k = i ∨ rd m k = 1) ↔ (s.at k = s.at i ∨ L (s.at k)) := or_congr (H.inj hk hi).symm (by
      have := M k hk; rw [Nat.zero_add] at this; rw [this]; exact bit_eq_one)
    rw [hZ, hX, c]
    dsimp only
    rw [H.take hk, List.filter_append]
    refine ⟨fun g => ?_, fun g => ?_⟩
    · rw [List.filter_cons_of_pos (by simpa using g), List.filter_nil, sl_len, List.length_append]
      exact ⟨rfl, congrArg _ (bit_congr decide_eq_true_iff)⟩
    · rw [List.filter_cons_of_neg (by simpa using g), List.filter_nil, List.append_nil]
      exact ⟨rfl, rfl⟩
  have z0 : (X 0).length = 0 ∧ (Z 0).length = 0 := by rw [hZ, hX]; exact ⟨rfl, rfl⟩
  have mk := H.masks.2
  rw [bit_congr e]
  clear e hX hZ
  vc_start; vc
  vc_for c = (X k).length ∧ d = (Z k).length ∧ c ≤ k ∧ d ≤ k
  · omega
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have hk : k < s.S.length := by omega
    obtain ⟨s1, s2⟩ := st k hk
    vc_split
    · have := s1 hc
      vc_step 1
      vc_call (bit_at O (j := s.at k) _ (H.place k hk) ⟨size_slice (by omega), bh.slice⟩ (H.mem hk).2.1)
      rw [mk] at h_j_bit
      have b1 := bit_le (p := s.at k ∈ inMask s.ms 16)
      vc
      omega
    · vc
      have := s2 hc
      omega
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc
    subst_vars
    first | rfl | exact bit_congr Iff.rfl
open Seal in
theorem sumu_spec (S : PartySlots s D sec) (hx : x.size = 64) (hi : i < s.S.length) : r_sumu.Does O [i] [x, sec, hd] fun r out =>
    (out 0).size = 64 ∧ Bnd (out 0) 256 ∧ (out 0).toList = sumU s D (s.at i) ∧ r = bit (∀ j ∈ s.bound (s.at i), (D.partySlot j).m1.isSome) := by
  obtain ⟨-, -, -, -, n4, -, -⟩ := H.nums
  have sh := H.size
  have bh := H.bnd
  have w := H.ok.2.2.1
  have ss := S.1
  have bs := S.2.1
  obtain ⟨G, hG⟩ : ∃ G : Nat → List Place, G = fun k => ((s.S.take k).filter (· ≠ s.at i)).filter (· ∈ inMask s.ms 0) := ⟨_, rfl⟩
  have e : s.bound (s.at i) = G (rd hd 4) := by rw [hG, n4]; dsimp only; rw [List.take_length]; rfl
  have st : ∀ k, k < s.S.length → G (k + 1) = if k ≠ i ∧ s.at k ∈ inMask s.ms 0 then G k ++ [s.at k] else G k := fun k hk => by
    have c := H.inj hk hi
    rw [hG]
    dsimp only
    rw [H.take hk, List.filter_append, List.filter_append]
    by_cases g : k = i
    · rw [List.filter_cons_of_neg (by simpa using c.2 g), if_neg fun x => x.1 g]; simp
    · rw [List.filter_cons_of_pos (by simpa using mt c.1 g), List.filter_nil]
      by_cases g' : s.at k ∈ inMask s.ms 0
      · rw [List.filter_cons_of_pos (by simpa using g'), if_pos ⟨g, g'⟩]; rfl
      · rw [List.filter_cons_of_neg (by simpa using g'), if_neg fun x => g' x.2]; simp
  have g0 : G 0 = [] := by rw [hG]; rfl
  have mk := H.masks.1
  unfold sumU
  rw [e]
  clear e hG
  vc_start; vc
  vc_for Bnd x 256 ∧ x.toList = sumOf ((G k).map fun j => vtag s D j (s.at i)) ∧ all = bit (∀ j ∈ G k, (D.partySlot j).m1.isSome)
  · rw [g0]
    exact ⟨Bnd.zeros (by decide), by rw [toList_zeros, hx]; rfl, (bit_pos nofun).symm⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have hk : k < s.S.length := by omega
    have s1 := st k hk
    vc_call (bit_at O (j := s.at k) _ (H.place k hk) ⟨size_slice (by omega), bh.slice⟩ (H.mem hk).2.1)
    rw [mk] at h_j_bit
    vc_split
    · have c : k ≠ i ∧ s.at k ∈ inMask s.ms 0 := ⟨hc.1, bit_eq_one.1 (h_j_bit ▸ hc.2)⟩
      rw [if_pos c] at s1
      vc_call slot_spec O H hi hk (Ne.symm c.1)
      obtain ⟨r1, r2⟩ := h_r_slot
      have g := S.2.2 k hk
      have f9 : rd sec (262144 * k + 9) = bit ((D.partySlot (s.at k)).m1.isSome = true) := by rw [partySlot_rd (by decide), g.flags.have'.1, sl_toNat]
      have b1 := bit_le (p := ∀ j ∈ G k, (D.partySlot j).m1.isSome)
      vc_step 2
      have ev : ∀ t, t < 64 → rd sec (y + t) = (vtag s D (s.at k) (s.at i)).getD t 0 := fun t ht => by
        rw [vtag, slab, getD_tab _ ht, ← g.data.m1 _ (by omega), ← partySlot_rd (by omega)]
        congr 1; omega
      vc_for Bnd x 256 ∧ Fill x x₀ (fun t => rd x₀ t ^^^ rd sec (y + t)) t
      · exact ⟨i1, Fill.start⟩
      · obtain ⟨j1, j2⟩ := inv
        have b3 := xor_lt (j1 t) (bs (y + t))
        vc
        exact ⟨j1.wr b3, j2.wr (by omega) (by rw [j2.here])⟩
      · vc
        have q := inv.2.is (n := 64) (by omega)
        refine ⟨inv.1, ?_, ?_⟩
        · have lv : vtag s D (s.at k) (s.at i) = (List.range 64).map fun t => rd sec (y + t) := by
            refine List.ext_getElem (by simp [vtag, slab, tab]) fun t h1 h2 => ?_
            have ht : t < 64 := by simpa using h2
            rw [List.getElem_map, List.getElem_range, ev t ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
          rw [s1, List.map_append, List.map_singleton, sumOf_snoc, ← i2, lv, q.toList, toList_eq_map (n := 64) (by omega), xorB, List.zipWith_map,
            List.zipWith_self]
        · rw [hall, i3, f9, mk_and, s1]
          exact bit_congr (by simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq])
    · rw [if_neg fun c => hc ⟨c.1, h_j_bit.trans (bit_pos c.2)⟩] at s1
      vc
      rw [s1]
      exact ⟨i1, i2, i3⟩
  · vc
    exact ⟨by omega, inv⟩
end Threshold.RPf
