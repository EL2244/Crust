import CoordinatorProg.RRingA
import MoulinProg.OOpen
/-! Marks, counts and the report. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

/-- What r_mark does to the entry of a party. -/
noncomputable def marked (D : PhaseCoord) (k : Nat) (h : PartySlot) : PartySlot :=
  if k = 0 then (if keyed D h ∧ ¬ h.named ∧ ¬ h.late ∧ ¬ h.ended ∧ h.opn = 0 then
    (if D.done then { h with out := 7, ended := true, sent := true }
    else if h.z = none then { h with opn := 6, out := 6, ended := true, sent := true } else h) else h)
  else if k = 1 then { h with late := h.late || decide (waits D h) }
  else if h.ended ∨ h.named then h else { h with out := if keyed D h then 7 else 8, ended := true, sent := decide (keyed D h) }
theorem marked_keeps {v : Place} (d : Data s h a) (g : Ok s v h) : Data s (marked D k h) a ∧ Ok s v (marked D k h) := by
  have c := g.chk
  have c4 := g.four
  unfold marked
  repeat' split
  all_goals first
    | exact ⟨d, g⟩
    | exact ⟨⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8, d.9, d.10, d.11, d.12⟩,
        g.lk, fun y => c (by dsimp only at y; omega), ⟨fun y => c4.1 (by dsimp only at y; omega), c4.2⟩, g.own, g.m1, g.sum, g.keys, g.ent, g.z⟩
theorem rw_flags (f : Flags h a) {p q : Nat} {c d e : Bool} (z : ∀ t, t ≠ 0 → t ≠ 1 → t ≠ 6 → t ≠ 7 → t ≠ 8 → rd b t = rd a t)
    (y : rd b 0 = p ∧ rd b 1 = q ∧ rd b 6 = c.toNat ∧ rd b 7 = d.toNat ∧ rd b 8 = e.toNat) :
    Flags { h with opn := p, out := q, late := c, ended := d, sent := e } b := by
  obtain ⟨⟨f0, f1, f2, f3, f4, fb⟩, ⟨f5, f6, f7, f8⟩, ⟨f9, fa, fc⟩, fe⟩ := f
  refine ⟨⟨y.1, y.2.1, ?_, ?_, ?_, ?_⟩, ⟨?_, y.2.2⟩, ⟨?_, ?_, ?_⟩, fun t ht => ?_⟩
  iterate 8 (rw [z _ (by omega) (by omega) (by omega) (by omega) (by omega)]; assumption)
  rw [z _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact fe t ht
theorem mark_spec (ha : a.size = 32) (ba : Bnd a 256) (f : Flags h a) (G : St s D st) :
    r_mark.Does O [k] [a, st] fun _ out => Bnd (out 0) 256 ∧ Flags (marked D k h) (out 0) := by
  have ss := G.size
  have e1 := G.nums.2.1
  obtain ⟨⟨f0, f1, f2, f3, f4, fb⟩, ⟨f5, f6, f7, f8⟩, ⟨f9, fa, fc⟩, fe⟩ := id f
  vc_start
  vc_call keyed_spec O ha f G
  vc_call waits_spec O ha f G
  have b1 : b ≤ 1 := h_r_keyed ▸ bit_le
  have c1 : c ≤ 1 := h_r_waits ▸ bit_le
  have o1 : rd a 6 ||| c < 256 := Nat.or_lt_two_pow (n := 8) (ba 6) (by omega)
  have q0 : ((((b = 1 ∧ rd a 5 = 0) ∧ rd a 6 = 0) ∧ rd a 7 = 0) ∧ rd a 0 = 0) ↔
      keyed D h ∧ ¬ h.named = true ∧ ¬ h.late = true ∧ ¬ h.ended = true ∧ h.opn = 0 := by
    rw [h_r_keyed, f5, f6, f7, f0, bit_eq_one, rw_nil, rw_nil, rw_nil]; simp only [and_assoc]
  have q1 : rd st 1 = 1 ↔ D.done = true := by rw [e1, rw_one]
  have q2 : rd a 12 = 0 ↔ h.z = none := by rw [fc]; cases h.z <;> simp
  have q3 : (rd a 7 = 0 ∧ rd a 5 = 0) ↔ ¬ (h.ended = true ∨ h.named = true) := by rw [f5, f7, rw_nil, rw_nil, not_or]
  unfold marked
  vc
  · rw [if_pos hc_0, if_pos (q0.1 hc_1), if_pos (q1.1 hc)]
    exact ⟨((ba.wr (by omega)).wr (by omega)).wr (by omega), rw_flags f (fun t _ _ _ _ _ => by simp [rd_wr, *]) (by simp [rd_wr, ha, f0, f6])⟩
  · rw [if_pos hc_0, if_pos (q0.1 hc_1), if_neg (mt q1.2 hc_2), if_pos (q2.1 hc)]
    exact ⟨(((ba.wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega),
      rw_flags f (fun t _ _ _ _ _ => by simp [rd_wr, *]) (by simp [rd_wr, ha, f6])⟩
  · rw [if_pos hc_0, if_pos (q0.1 hc_1), if_neg (mt q1.2 hc_2), if_neg (mt q2.2 hc)]
    exact ⟨ba, f⟩
  · rw [if_pos hc_0, if_neg (mt q0.2 hc)]
    exact ⟨ba, f⟩
  · rw [if_neg hc_0, if_pos hc]
    have : rd a 6 ||| c = (h.late || decide (waits D h)).toNat := by
      rw [f6, h_r_waits]; by_cases w : waits D h <;> cases h.late <;> simp [bit, w]
    exact ⟨ba.wr o1, rw_flags f (fun t _ _ _ _ _ => rd_wr_ne ‹_›) (by rw [this]; simp [rd_wr, ha, f0, f1, f7, f8])⟩
  · rw [if_neg hc_0, if_neg hc_1, if_neg (q3.1 hc)]
    refine ⟨((ba.wr (by omega)).wr (by omega)).wr (by omega), rw_flags f (fun t _ _ _ _ _ => by rw [rd_wr_ne ‹_›, rd_wr_ne ‹_›, rd_wr_ne ‹_›]) ?_⟩
    rw [h_r_keyed]
    by_cases w : keyed D h <;> simp [rd_wr, ha, f0, f6, bit, w]
  · rw [if_neg hc_0, if_neg hc_1, if_pos (Classical.not_not.1 (mt q3.2 hc))]
    exact ⟨ba, f⟩
theorem rw_code : ∀ (I : List Nat) (y t : Nat) (ht : t < I.length), Has a y (I.flatMap (le 2)) → I[t] < 8192 →
    rd a (y + 2 * t) + 256 * rd a (y + (2 * t + 1)) = I[t]
  | c :: I, y, 0, _, g, z => by
    rw [List.flatMap_cons, has_append, Seal.le2 (b := c) z] at g
    have a0 := g.1.get (k := 0) (by simp)
    have a1 := g.1.get (k := 1) (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at a0 a1
    show rd a (y + 0) + 256 * rd a (y + 1) = c
    omega
  | c :: I, y, t + 1, ht, g, z => by
    rw [List.flatMap_cons, has_append, length_le] at g
    have := rw_code I (y + 2) t (by simpa using ht) g.2 z
    rw [show y + 2 * (t + 1) = y + 2 + 2 * t by omega, show y + (2 * (t + 1) + 1) = y + 2 + (2 * t + 1) by omega]
    exact this
variable (H : Hd o s hd)
include H
theorem back_spec (hk : k ≤ 8) : r_back.Does O [k] [hd] fun r _ => r = bit (back s.I k ≠ []) := by
  have ok := H.ok; have sh := H.size; have bh := H.bnd
  have w5 := H.nums.2.2.2.2.2.1
  vc_start; vc
  vc_for r = bit (∃ t, t < k ∧ g / 2 < t ∧ cod (slice hd 8 8) t < 992)
  · exact (bit_neg nofun).symm
  · vc_call code_run O (s := slice hd 8 8) bh.slice (by rw [size_slice (by omega)]; omega) (by omega)
    vc
    · exact (bit_pos ⟨k, by omega, by omega, by omega⟩).symm
    · refine inv.trans (bit_same ⟨fun ⟨t, y⟩ => ⟨t, by omega, y.2⟩, fun ⟨t, y, z⟩ => ⟨t, ?_, z⟩⟩)
      by_cases e : t = k
      · subst e; omega
      · omega
  · vc
    have ln : s.I.dropLast.length = s.n := (List.length_map _).symm
    have cd : ∀ t (ht : t < s.I.dropLast.length), cod (slice hd 8 8) t = s.I.dropLast[t] := fun t ht => by
      have lt := H.codes.2.1.2.2.2.2.2.1 _ (List.getElem_mem ht)
      rw [List.getElem_dropLast] at lt ⊢
      rw [cod, rd_slice_lt (by omega), rd_slice_lt (by omega)]
      exact rw_code _ _ _ _ H.codes.1 (by omega)
    refine inv.trans (bit_same ?_)
    rw [E2E.back, Ne, List.filter_eq_nil_iff, w5, ← ln]
    refine ⟨fun ⟨t, h1, h2, h3⟩ y => y (s.I.dropLast[t] + 32) (List.mem_map_of_mem (List.mem_drop_iff_getElem.2 ⟨t - (k / 2 + 1), by omega, ?_⟩))
      (decide_eq_true (by rw [← cd t h1]; omega)), fun y => Classical.byContradiction fun z => y fun c hc w => ?_⟩
    · congr 1; omega
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
      obtain ⟨t, h1, rfl⟩ := List.mem_drop_iff_getElem.1 he
      exact z ⟨k / 2 + 1 + t, by omega, by omega, by rw [cd _ (by omega)]; have := of_decide_eq_true w; omega⟩
variable (S : PartySlots s D sec) (G : St s D st)
include S G
theorem each_spec (e : u = s.S.length) (hk : k ≤ 2) : r_each.Does O [u, k] [sec, st] fun _ out =>
    PartySlots s (if k = 0 then release s D else if k = 1 then overdue s D else close s D) (out 0) := by
  have ok := H.ok; have sz := S.1; have ss := G.size
  have es : ∀ i, i < s.S.length → (if k = 0 then release s D else if k = 1 then overdue s D else close s D).partySlot (s.at i) =
      marked D k (D.partySlot (s.at i)) := fun i hi => by
    unfold marked
    split
    · exact if_pos (H.mem hi).1
    · split <;> exact if_pos (H.mem hi).1
  generalize (if k = 0 then release s D else if k = 1 then overdue s D else close s D) = E at es
  vc_start
  vc_for Upto s D E sec i
  · exact Upto.start S _
  · have hi : i < s.S.length := by omega
    have g := inv.here hi
    have bs := inv.2.1
    vc_call mark_spec O (h := D.partySlot (s.at i)) (size_slice (by omega)) bs.slice (g.flags.keep fun z hz => by rw [rd_slice_lt hz, partySlot_rd (by omega)]) G
    vc
    have bb := bs.splice (o := 262144 * i) h_r_mark.1
    have s2 := g.data.size
    have s1 : (partySlotOf (splice sec (262144 * i) sec') i).size = 262144 := size_slice (by rw [size_splice]; omega)
    have m := marked_keeps (D := D) (k := k) (g.data.low H g.ok.keys.1 (s1.trans s2.symm) fun z hz => by
      by_cases c : z < 262144
      · rw [← partySlot_rd c, ← partySlot_rd c, rd_splice_out (by omega)]
      · rw [rd_of_le (by omega), rd_of_le (by omega)]) g.ok
    refine inv.step size_splice bb (fun n hn => rd_splice_out (by omega)) ?_
    rw [es i hi]
    exact ⟨bb.slice, h_r_mark.2.keep fun z hz => by rw [← partySlot_rd (by omega), rd_splice_add (by omega) (by omega)], m.1, m.2⟩
  · vc
    exact (e ▸ inv).fin
theorem count_spec (e : u = s.S.length) (hk : k ≤ 2) : r_count.Does O [u, k] [sec, st] fun r _ => r ≤ 128 ∧ (k = 0 → (r ≠ 0 ↔ Busy s D)) ∧
    (k = 1 → r = (s.S.filter fun i => keyed D (D.partySlot i) ∧ ¬ (D.partySlot i).named).length) ∧ (k = 2 → (r ≠ 0 ↔ ∃ i ∈ s.S, waits D (D.partySlot i))) := by
  have ok := H.ok; have sz := S.1; have ss := G.size; have bs := S.2.1
  obtain ⟨p, hp⟩ : ∃ p : Place → Bool, ∀ v, p v = true ↔ if k = 0 then 2 ≤ (D.partySlot v).out ∧ (D.partySlot v).out ≤ 6
    else if k = 1 then keyed D (D.partySlot v) ∧ ¬ (D.partySlot v).named = true else waits D (D.partySlot v) := ⟨fun v => decide _, fun _ => decide_eq_true_iff⟩
  vc_start; vc
  vc_for c ≤ i ∧ c = ((s.S.take i).filter p).length
  · exact ⟨Nat.le_refl _, by simp⟩
  · have hi : i < s.S.length := by omega
    have g := S.2.2 i hi
    have lo := rw_low H S hi
    have nx := rw_cnt H p hi
    have bl := bit_le (p := p (s.at i) = true)
    obtain ⟨i1, i2⟩ := inv
    vc_step 1
    subst hy
    vc_split
    · have : bit (2 ≤ rd sec (262144 * i + 1) ∧ rd sec (262144 * i + 1) ≤ 6) = bit (p (s.at i) = true) :=
        bit_same (by rw [hp, if_pos hc, partySlot_rd (by decide), g.flags.nums.2.1])
      vc
      omega
    · vc_split
      · vc_call keyed_spec O lo.1 lo.2 G
        have : r_keyed_r &&& bit (rd sec (262144 * i + 5) = 0) = bit (p (s.at i) = true) := by
          rw [h_r_keyed, rw_and]
          exact bit_same (by rw [hp, if_neg hc_0, if_pos hc, partySlot_rd (by decide), g.flags.bits.1, rw_nil])
        vc
        omega
      · vc_call waits_spec O lo.1 lo.2 G
        have : r_waits_r = bit (p (s.at i) = true) := h_r_waits.trans (bit_same (by rw [hp, if_neg hc_0, if_neg hc]))
        vc
        omega
  · vc
    obtain ⟨i1, i2⟩ := inv
    rw [e, List.take_length] at i2
    refine ⟨by omega, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · rw [i2, rw_pos]; simp only [hp, if_pos z]; rfl
    · rw [i2]
      exact congrArg List.length (List.filter_congr fun v _ => Bool.eq_iff_iff.2 (by rw [hp, if_neg (by omega), if_pos z, decide_eq_true_iff]))
    · rw [i2, rw_pos]; simp only [hp, if_neg (show ¬ k = 0 by omega), if_neg (show ¬ k = 1 by omega)]
end Threshold.RPf
