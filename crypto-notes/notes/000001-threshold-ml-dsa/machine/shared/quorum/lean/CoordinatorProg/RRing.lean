import CoordinatorProg.RPoint
import CoordinatorProg.RSeal
import CoordinatorProg.RRingA
/-! The calls that are due. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
variable (H : Hd o s hd) (S : PartySlots s D sec)
include H S
theorem offer_spec (hm : m.size = 128 ∧ Bnd m 2) (hi : i < s.S.length) : r_offer.Does O [i] [m, sec, hd] fun r out =>
    Bnd (out 0) 2 ∧ Mk s (out 0) 0 (offer s D (s.at i) · = true) ∧ r = (s.S.filter (offer s D (s.at i))).length := by
  obtain ⟨sm, bm⟩ := hm
  have ok := H.ok; have sz := S.1; have bs := S.2.1; have sh := H.size; have bh := H.bnd
  have w4 := H.nums.2.2.2.2.1
  have g := S.2.2 i hi
  have k3 := g.ok.keys.1
  have sl := stage_le (D.partySlot (s.at i))
  vc_start
  vc_call stage_spec O (rw_low H S hi).1 (rw_low H S hi).2
  vc
  have ej : j = (D.partySlot (s.at i)).keys.length := by rw [hj, partySlot_rd (by decide)]; exact g.flags.nums.2.2.2.2.2
  have ek : k = stage (D.partySlot (s.at i)) := by omega
  vc_for Bnd m 2 ∧ c ≤ u ∧ (∀ v, v < u → rd m v = bit (offer s D (s.at i) (s.at v) = true)) ∧ c = ((s.S.take u).filter (offer s D (s.at i))).length
  · exact ⟨bm, by omega, nofun, by simp⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have hu : u < s.S.length := by omega
    have gu := S.2.2 u hu
    vc_step 1
    vc_cut b = bit (if k = 2 then (D.partySlot (s.at u)).m1.isSome = true else if k = 5 then gives D (s.at i) j (s.at u) ∧ ¬ (D.partySlot (s.at i)).pass j (s.at u) = true
      else has D (k - 3) (s.at u))
    · vc_split
      · vc
        rw [hb, partySlot_rd (by decide), gu.flags.have'.1, rw_bit]
        exact bit_same (by rw [if_pos hc])
      · vc_split
        · vc_call has_spec O H S (k := k - 3) (by omega) hu
          vc
          rw [h_r_has]
          exact bit_same (by rw [if_neg hc_0, if_neg hc])
        · vc_split
          · vc_call gives_spec O H S hi hc hu
            vc
            rw [hb, h_r_gives, rw_mk H (g.data.pass j hc) (by omega) hu (by omega), rw_and]
            exact bit_same (by rw [if_neg hc_0, if_pos (by omega)]; simp only [bit_eq_zero])
          · vc
            refine (bit_neg ?_).symm
            rw [if_neg hc_0, if_pos (by omega)]
            rintro ⟨⟨-, ⟨-, y⟩, -⟩, -⟩
            obtain ⟨e, y⟩ := Option.isSome_iff_exists.1 y
            have := (gu.ok.ent _ _ y).1
            omega
    vc_cut b = bit (offer s D (s.at i) (s.at u) = true)
    · vc_split
      · vc
        refine (bit_neg fun y => ?_).symm
        exact (H.peer hu hi).1.1 (of_decide_eq_true y).1 hc
      · vc
        rw [hcut]
        refine bit_same ?_
        unfold offer
        rw [decide_eq_true_iff, ← ek, ← ej]
        rw [and_iff_right ((H.peer hu hi).1.2 hc)]
        split
        · rfl
        · split <;> rw [decide_eq_true_iff]
    have b1 : b ≤ 1 := hcut ▸ bit_le
    vc
    refine ⟨i1.wr (by omega), by omega, fun v hv => ?_, by rw [rw_cnt H _ hu, ← hcut]; omega⟩
    rw [rd_wr]; split
    · next y => rw [y.1, hcut]
    · exact i3 v (by omega)
  · vc
    obtain ⟨i1, -, i3, i4⟩ := inv
    rw [w4] at i3 i4
    rw [List.take_length] at i4
    exact ⟨i1, fun v hv => by rw [Nat.zero_add, i3 v hv]; exact bit_same Iff.rfl, i4⟩
theorem due_spec (G : St s D st) (hm : m.size = 128) (M : Mk s m 0 (offer s D (s.at i) · = true)) (hi : i < s.S.length)
    (e : k = (s.S.filter (offer s D (s.at i))).length) : r_due.Does O [i, k] [m, sec, st, hd] fun r _ => r = bit (Due s D (s.at i)) := by
  have ok := H.ok; have sz := S.1; have bs := S.2.1; have sh := H.size; have bh := H.bnd
  have w4 := H.nums.2.2.2.2.1
  have w2 := H.nums.2.2.1
  have g := S.2.2 i hi
  have k3 := g.ok.keys.1
  have sl := stage_le (D.partySlot (s.at i))
  have ss := G.size; have bt := G.bnd
  have lo := rw_low H S hi
  have r0 : rd sec (262144 * i) = _ := rw_zero.trans g.flags.nums.1
  have r2 : rd sec (262144 * i + 2) = _ := (partySlot_rd (by decide)).trans g.flags.nums.2.2.1
  have r5 : rd sec (262144 * i + 5) = _ := (partySlot_rd (by decide)).trans g.flags.bits.1
  have r6 : rd sec (262144 * i + 6) = _ := (partySlot_rd (by decide)).trans g.flags.bits.2.1
  have r7 : rd sec (262144 * i + 7) = _ := (partySlot_rd (by decide)).trans g.flags.bits.2.2.1
  have r11 : rd sec (262144 * i + 11) = _ := (partySlot_rd (by decide)).trans g.flags.nums.2.2.2.2.2
  vc_start
  vc_step 1
  subst hy
  vc_call stage_spec O lo.1 lo.2
  vc
  vc_call keyed_spec O lo.1 lo.2 G
  have ej := hj.trans r11
  obtain ⟨A, hA⟩ : ∃ A : Prop, A ↔ (D.partySlot (s.at i)).opn = 0 ∧ ¬ (D.partySlot (s.at i)).named = true ∧ ¬ (D.partySlot (s.at i)).late = true ∧
    ¬ (D.partySlot (s.at i)).ended = true ∧ ¬ keyed D (D.partySlot (s.at i)) := ⟨_, Iff.rfl⟩
  have due : Due s D (s.at i) ↔ A ∧ if k = 5 then (D.C (2 + j)).isSome = true ∧ 0 < k_0 ∧ 2 * s.f < (points s D (s.at i) j).length
      else ((D.partySlot (s.at i)).last ≠ k ∨ ∃ u, offer s D (s.at i) u = true ∧ ¬ (D.partySlot (s.at i)).gave u = true) ∧
        if k = 2 then s.Wide (s.at i) (offer s D (s.at i) · = true) else (D.C (k - 3)).isSome = true ∧ 2 * s.f ≤ k_0 := by
    rw [hA, ej, h_r_stage, e]
    simp only [and_assoc]
    exact Iff.rfl
  rw [rw_same due]
  vc_cut ok = bit A
  · vc
    exact bit_same (by rw [hA, r0, r5, r6, r7, h_r_keyed, bit_eq_zero, rw_nil, rw_nil, rw_nil]; simp only [and_assoc])
  have o1 : ok ≤ 1 := hcut ▸ bit_le
  clear due hA r0 r5 r6 r7 lo
  vc
  · vc_call points_spec O H S hi (j := j) hc (k := 1) ⟨size_zeros, Bnd.zeros (by decide)⟩ (Nat.le_refl _)
    vc
    have p : n = (points s D (s.at i) j).length := h_r_points.2.2.trans (congrArg List.length (List.filter_congr fun _ _ => by simp))
    rw [hok, hcut, show 10 + j = 8 + (2 + j) by omega, G.known.1 _ (by omega), rw_bit, rw_and, rw_and, rw_and]
    exact bit_same (by rw [if_pos hc_0, hd, w2, p]; simp only [and_assoc])
  · refine (bit_neg fun y => ?_).symm
    rw [if_pos hc_0, G.known.2 _ (by omega)] at y
    cases y.2.1
  · vc_for fresh = bit ((D.partySlot (s.at i)).last ≠ k ∨ ∃ v, v < u ∧ offer s D (s.at i) (s.at v) = true ∧ ¬ (D.partySlot (s.at i)).gave (s.at v) = true)
    · exact bit_same (by rw [r2]; simp)
    · have hu : u < s.S.length := by omega
      have m1 : rd m u = _ := (Nat.zero_add u ▸ M u hu :)
      have m2 : rd sec (262144 * i + 128 + u) = _ := rw_mk H g.data.gave (by omega) hu (by omega)
      vc
      rw [hfresh, inv, m1, m2, rw_not, rw_and, mk_or]
      refine bit_same ⟨fun y => ?_, fun y => ?_⟩
      · rcases y with (y | ⟨v, y, z⟩) | y
        · exact .inl y
        · exact .inr ⟨v, by omega, z⟩
        · exact .inr ⟨u, by omega, y⟩
      · rcases y with y | ⟨v, y, z⟩
        · exact .inl (.inl y)
        · by_cases c : v = u
          · exact .inr (c ▸ z)
          · exact .inl (.inr ⟨v, by omega, z⟩)
    · have fr : (∃ v, v < rd hd_0 4 ∧ offer s D (s.at i) (s.at v) = true ∧ ¬ (D.partySlot (s.at i)).gave (s.at v) = true) ↔
          ∃ u, offer s D (s.at i) u = true ∧ ¬ (D.partySlot (s.at i)).gave u = true := by
        refine ⟨fun ⟨v, _, z⟩ => ⟨_, z⟩, fun ⟨v, z⟩ => ?_⟩
        obtain ⟨t, ht, rfl⟩ := H.pos (List.mem_filter.1 (of_decide_eq_true z.1).1).1
        exact ⟨t, by omega, z⟩
      vc
      · vc_call wide_spec O H hm M hi
        vc
        rw [hok, hcut, inv, h_r_wide, rw_and, rw_and]
        exact bit_same (by rw [if_neg hc_0, if_pos hc, fr, and_assoc])
      · rw [hok, hcut, inv, show 5 + k = 8 + (k - 3) by omega, G.known.1 _ (by omega), rw_bit, rw_and, rw_and, rw_and]
        exact bit_same (by rw [if_neg hc_0, if_neg hc, fr, hd, w2]; simp only [and_assoc])
theorem ring_spec (G : St s D st) : r_ring.Does O [] [sec, st, hd] fun _ out => PartySlots s (ring s D) (out 0) := by
  have ok := H.ok; have sz := S.1; have bs := S.2.1; have sh := H.size; have bh := H.bnd
  have w4 := H.nums.2.2.2.2.1
  have ss := G.size
  vc_start
  vc_for Bnd m 2 ∧ ∀ v, v < i → rd due v = bit (Due s D (s.at v)) ∧ Mk s (slice m (128 * v) 128) 0 (offer s D (s.at v) · = true)
  · exact ⟨Bnd.zeros (by decide), nofun⟩
  · obtain ⟨i1, i2⟩ := inv
    have hi : i < s.S.length := by omega
    vc_call offer_spec O H S (m := slice m (128 * i) 128) ⟨size_slice (by omega), i1.slice⟩ hi
    obtain ⟨o1, o2, o3⟩ := h_r_offer
    vc_call due_spec O H S G sz_m' o2 hi o3
    have : r_due_r ≤ 1 := h_r_due ▸ bit_le
    vc
    refine ⟨i1.splice o1, fun v hv => ?_⟩
    by_cases c : v = i
    · subst c
      rw [rd_wr_same (by omega), slice_splice_same sz_m' (by omega)]
      exact ⟨h_r_due, o2⟩
    · rw [rd_wr_ne c, slice_splice_row sz_m' (Ne.symm c)]
      exact i2 v (by omega)
  · obtain ⟨i1, i2⟩ := inv
    vc_for Upto s D (ring s D) sec i
    · exact Upto.start S _
    · have hi : i < s.S.length := by omega
      obtain ⟨d1, d2⟩ := i2 i hi_i
      have g := inv.here hi
      have bs' := inv.2.1
      have es : (ring s D).partySlot (s.at i) = _ := if_pos (H.mem hi).1
      vc_split
      · vc_step 1
        subst hy
        vc_call stage_spec O (h := D.partySlot (s.at i)) (size_slice (by omega)) (g.flags.keep fun z hz => by rw [rd_slice_lt hz, partySlot_rd (by omega)])
        have sl := stage_le (D.partySlot (s.at i))
        vc
        have du : Due s D (s.at i) := bit_eq_one.1 (d1 ▸ hc)
        rw [if_pos du] at es
        generalize hb : splice _ _ _ = b
        have bb : Bnd b 256 := hb ▸ ((((bs'.wr (by omega)).wr (by omega)).wr (by omega)).wr (bs' _)).splice (i1.slice.mono (by decide))
        have sb : b.size = sec.size := by rw [← hb]; simp only [size_splice, size_wr]
        have rb : ∀ n, rd b n = if 262144 * i + 128 ≤ n ∧ n < 262144 * i + 256 then rd (slice m (128 * i) 128) (n - (262144 * i + 128))
            else if n = 262144 * i + 4 then rd sec (262144 * i + 11) else if 262144 * i ≤ n ∧ n ≤ 262144 * i + 2 then k else rd sec n := fun n => by
          rw [← hb, rd_splice, rd_wr, rd_wr, rd_wr, rd_wr]
          simp only [size_wr, sz_sec', sz_sec]
          repeat' split
          all_goals first | omega | with_reducible rfl
        have kp : ∀ t, t < 262144 → 2 < t → t ≠ 4 → t < 128 ∨ 256 ≤ t → rd (partySlotOf b i) t = rd (partySlotOf sec i) t := fun t h1 h2 h3 h4 => by
          rw [← partySlot_rd h1, ← partySlot_rd h1, rb, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have k0 : ∀ t, t ≤ 2 → rd (partySlotOf b i) t = stage (D.partySlot (s.at i)) := fun t h1 => by
          rw [← partySlot_rd (by omega), rb, if_neg (by omega), if_neg (by omega), if_pos (by omega), h_r_stage]
        have k4 : rd (partySlotOf b i) 4 = (D.partySlot (s.at i)).keys.length := by
          rw [← partySlot_rd (by omega), rb, if_neg (by omega), if_pos rfl, partySlot_rd (by omega), g.flags.nums.2.2.2.2.2]
        have s1 : (partySlotOf b i).size = 262144 := size_slice (by omega)
        have s2 := g.data.size
        have d := rw_data (b := partySlotOf b i) H g.data g.ok.keys.1 (by omega) (fun z hz => by
          by_cases c : z < 262144
          · exact kp z c (by omega) (by omega) (.inr hz)
          · rw [rd_of_le (by omega), rd_of_le (by omega)]) (g := offer s D (s.at i)) fun v hv => by
            rw [← partySlot_rd (by omega), rb, if_pos (by omega), ← d2 v hv]; exact congrArg _ (by omega)
        refine inv.step sb bb (fun n hn => by rw [rb, if_neg (by omega), if_neg (by omega), if_neg (by omega)]) ?_
        rw [es]
        obtain ⟨⟨-, -, -, f1, -, f2⟩, ⟨f3, f4, f5, f6⟩, ⟨f7, f8, f9⟩, fa⟩ := g.flags
        refine ⟨bb.slice, ⟨⟨k0 _ (by omega), k0 _ (by omega), k0 _ (by omega), ?_, k4, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun t ht => ?_⟩,
          ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8, d.9, d.10, d.11, d.12⟩,
          g.ok.lk, fun y => ?_, ⟨sl.2.2, g.ok.four.2⟩, decide_eq_false fun y => (H.peer hi hi).1.1 y.1 rfl, g.ok.m1, g.ok.sum, g.ok.keys, g.ok.ent, g.ok.z⟩
        iterate 9 (rw [kp _ (by omega) (by omega) (by omega) (by omega)]; assumption)
        · rw [kp _ (by omega) (by omega) (by omega) (by omega)]; exact fa t ht
        · have z := du.2.2.2.2.2
          rw [if_pos (y.elim id id)] at z
          refine Classical.byContradiction fun c => ?_
          rw [G.known.2 _ (by dsimp only at c; omega)] at z
          cases z.1
      · vc
        exact inv.skip hi (es.trans (if_neg fun y => hc (d1.trans (bit_pos y))))
    · vc
      exact (w4 ▸ inv).fin
end Threshold.RPf
