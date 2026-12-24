import CoordinatorProg.RRing
import CoordinatorProg.RWaveA
/-! The end of a wave. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
/-- ring, then release where it is due. wave is what next does after think. -/
noncomputable def calls (s : Sheet) (D : PhaseCoord) : PhaseCoord := let D := ring s D
  if D.done ∨ D.refused ∨ 2 * s.f < (s.S.filter fun i => keyed D (D.partySlot i) ∧ ¬ (D.partySlot i).named).length ∨ ¬ Busy s D then release s D else D
noncomputable def wave (s : Sheet) (D : PhaseCoord) (late : Bool) : PhaseCoord :=
  if D.void ∨ D.done ∧ back s.I D.chalIx = [] then close s D else
  let D := if late then overdue s D else D
  if 9 ≤ D.lates then close s D else
  let D := calls s D
  if Busy s D ∨ ¬ late ∧ ∃ i ∈ s.S, waits D (D.partySlot i) then D else close s D
theorem next_eq (late : Bool) : next o s D late = if D.over then D else wave s (think o s D) late := rfl
theorem calls_eq : ∃ g, calls s D = { D with partySlot := g } := by
  unfold calls; dsimp only; split <;> exact ⟨_, rfl⟩
theorem wave_same (late : Bool) : (wave s D late).C = D.C ∧ (wave s D late).picks = D.picks ∧ (wave s D late).sig = D.sig := by
  unfold wave; dsimp only
  obtain ⟨g, e⟩ := calls_eq (s := s) (D := if late then overdue s D else D)
  rw [e]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩
theorem St.reslot (G : St s D st) (g : Place → PartySlot) : St s { D with partySlot := g } st := ⟨G.1, G.2, G.3, G.4, G.5⟩
theorem St.close (G : St s D st) : St s (close s D) (wr st 4 1) := by
  have z := G.size
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := G.nums
  refine ⟨size_wr.trans z, G.bnd.wr (by decide), ⟨?_, ?_, ?_, ?_, rd_wr_same (by omega), ?_, ?_, ?_⟩, G.chalIx,
    fun k hk => (rd_wr_ne (by omega)).trans (G.known.1 k hk), G.known.2⟩
  all_goals (rw [rd_wr_ne (by decide)]; assumption)
theorem St.overdue (G : St s D st) : St s (overdue s D) (wr st 7 (rd st 7 + bit (rd st 7 < 9))) := by
  have z := G.size
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := G.nums
  have e : rd st 7 + bit (rd st 7 < 9) = min (D.lates + 1) 9 := by unfold bit; split <;> omega
  refine ⟨size_wr.trans z, G.bnd.wr (by omega), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (rd_wr_same (by omega)).trans e⟩, G.chalIx,
    fun k hk => (rd_wr_ne (by omega)).trans (G.known.1 k hk), G.known.2⟩
  all_goals (rw [rd_wr_ne (by decide)]; assumption)
variable (H : Hd o s hd) (S : PartySlots s D sec) (G : St s D st)
include H S G
theorem calls_spec : r_calls.Does O [k] [sec, st, hd] fun r out => PartySlots s (calls s D) (out 0) ∧
    r = bit (Busy s (calls s D) ∨ k ≠ 1 ∧ ∃ i ∈ s.S, waits (calls s D) ((calls s D).partySlot i)) := by
  have ok := H.ok; have sz := S.1; have ss := G.size; have sh := H.size; have bh := H.bnd
  have w4 := H.nums.2.2.2.2.1
  have w2 := H.nums.2.2.1
  have G1 : St s (ring s D) st := G.reslot _
  have G2 : St s (calls s D) st := by obtain ⟨g, e⟩ := calls_eq (s := s) (D := D); rw [e]; exact G.reslot _
  vc_start
  vc_step 1
  have ew := hw.trans w4
  vc_call ring_spec O H S G
  vc_call count_spec O H h_r_ring G1 ew (k := 1) (by decide)
  have c1 := h_r_count.2.2.1 rfl
  vc_call count_spec O H h_r_ring G1 ew (k := 0) (by decide)
  have c0 := h_r_count.2.1 rfl
  have q : (((rd st 1 = 1 ∨ rd st 3 = 1) ∨ 2 * rd hd 2 < keys) ∨ calls = 0) ↔ (ring s D).done = true ∨ (ring s D).refused = true ∨
      2 * s.f < (s.S.filter fun i => keyed (ring s D) ((ring s D).partySlot i) ∧ ¬ ((ring s D).partySlot i).named).length ∨ ¬ Busy s (ring s D) := by
    rw [G1.nums.2.1, G1.nums.2.2.2.1, rw_one, rw_one, w2, ← c1, ← c0, Classical.not_not]; simp only [or_assoc]
  vc_cut PartySlots s (RPf.calls s D) sec
  · vc_split
    · vc_call each_spec O H h_r_ring G1 ew (k := 0) (by decide)
      vc
      rwa [show RPf.calls s D = release s (ring s D) from if_pos (q.1 hc)]
    · vc
      rwa [show RPf.calls s D = ring s D from if_neg (mt q.2 hc)]
  vc_call count_spec O H hcut G2 ew (k := 0) (by decide)
  have d0 := h_r_count.2.1 rfl
  vc_call count_spec O H hcut G2 ew (k := 2) (by decide)
  have d2 := h_r_count.2.2.2 rfl
  vc
  exact ⟨hcut, bit_same (by rw [d0, d2])⟩
theorem wave_spec : r_wave.Does O [k] [sec, st, hd] fun _ out => PartySlots s (wave s D (k = 1)) (out 0) ∧ St s (wave s D (k = 1)) (out 1) := by
  have ok := H.ok; have sz := S.1; have ss := G.size; have sh := H.size; have bh := H.bnd; have bt := G.bnd
  have w4 := H.nums.2.2.2.2.1
  obtain ⟨n0, n1, n2, -, -, -, -, n7⟩ := G.nums
  vc_start
  vc_call back_spec O H (k := rd st 0) (n0 ▸ G.chalIx.1)
  vc_step 1
  have q : (rd st 2 = 0 ∧ (rd st 1 = 0 ∨ b = 1)) ↔ ¬ (D.void = true ∨ D.done = true ∧ E2E.back s.I D.chalIx = []) := by
    rw [n1, n2, h_r_back, n0, rw_nil, rw_nil, bit_eq_one, not_or, Classical.not_and_iff_not_or_not]
  vc_cut ∃ E, PartySlots s E sec ∧ St s E st ∧ wave s D (k = 1) = if stay = 0 then close s E else E
  · vc_split
    · have e1 : wave s D (k = 1) = _ := if_neg (q.1 hc)
      vc_cut PartySlots s (if decide (k = 1) then overdue s D else D) sec ∧ St s (if decide (k = 1) then overdue s D else D) st
      · vc_split
        · vc_call each_spec O H S G w4 (k := 1) (by decide)
          have := bit_le (p := rd st 7 < 9)
          vc
          rw [if_pos (decide_eq_true hc)]
          exact ⟨h_r_each, G.overdue⟩
        · vc
          rw [if_neg (mt of_decide_eq_true hc)]
          exact ⟨S, G⟩
      generalize (if decide (k = 1) then overdue s D else D) = E at e1 hcut
      obtain ⟨S1, G1⟩ := hcut
      have m7 := G1.nums.2.2.2.2.2.2.2
      vc_split
      · vc_call calls_spec O H S1 G1
        vc
        refine ⟨_, h_r_calls.1, by obtain ⟨g, e⟩ := calls_eq (s := s) (D := E); rw [e]; exact G1.reslot _, ?_⟩
        rw [e1, if_neg (by omega), h_r_calls.2]
        simp only [bit_eq_zero, ite_not, decide_eq_true_eq]
      · vc
        exact ⟨E, S1, G1, by rw [e1, if_pos (by omega), if_pos rfl]⟩
    · vc
      exact ⟨D, S, G, (if_pos (Classical.not_not.1 (mt q.2 hc))).trans (if_pos rfl).symm⟩
  obtain ⟨E, S1, G1, e⟩ := hcut
  rw [e]
  vc
  · vc_call each_spec O H S1 G1 w4 (k := 2) (by decide)
    vc
    rw [if_pos hc]
    exact ⟨h_r_each, G1.close⟩
  · rw [if_neg hc]
    exact ⟨S1, G1⟩
theorem report_spec (Z : Sg D sig) (e : u = s.S.length) (z : out = Lang.zeros 5143) : r_report.Does O [u] [out, sec, st, sig] fun _ r =>
    rd st 5 ≤ 1 ∧ (slice (r 0) 0 (516 + 4627 * rd st 5)).toList = report s D := by
  have ok := H.ok; have sz := S.1; have ss := G.size; have bs := S.2.1; have bt := G.bnd
  have sg := Z.1
  obtain ⟨n0, n1, n2, -, n4, n5, -⟩ := G.nums
  have b5 : rd st 5 ≤ 1 := n5 ▸ bit_le
  obtain ⟨F, hF⟩ : ∃ F : Nat → (PartySlot → Nat) → Nat → Nat, ∀ i g t, F i g t = if t < i then g (D.partySlot (s.at t)) else 0 := ⟨_, fun _ _ _ => rfl⟩
  subst z
  vc_start; vc
  vc_for (slice out 0 4).toList = [D.chalIx, D.done.toNat, D.over.toNat, D.void.toNat] ∧ ∀ t, t < 128 → rd out (4 + t) = F i (·.named.toNat) t ∧
    rd out (132 + t) = F i (·.late.toNat) t ∧ rd out (260 + t) = F i (·.out) t ∧ rd out (388 + t) = F i (·.sent.toNat) t
  · refine ⟨?_, fun t ht => ?_⟩
    · rw [toList_slice_map (by simp), ← n0, ← n1, ← n2, ← n4]; simp [List.range_succ, rd_wr]
    · simp only [hF, Nat.not_lt_zero, if_false]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_zeros]
  · have g := (S.2.2 i (by omega)).flags
    vc
    rw [partySlot_rd (by decide), partySlot_rd (by decide), partySlot_rd (by decide), partySlot_rd (by decide), g.bits.1, g.bits.2.1, g.bits.2.2.2, g.nums.2.1]
    refine ⟨by rw [slice_wr_out (by omega), slice_wr_out (by omega), slice_wr_out (by omega), slice_wr_out (by omega)]; exact inv.1, fun t ht => ?_⟩
    have := inv.2 t ht
    simp only [hF, rd_wr, size_wr, sz_out] at this ⊢
    by_cases c : t = i
    · subst c
      refine ⟨?_, ?_, ?_, ?_⟩ <;> repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])
    · have y : t < i + 1 ↔ t < i := by omega
      simp only [y]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · exact this.1
      · exact this.2.1
      · exact this.2.2.1
      · exact this.2.2.2
  · vc
    have row : ∀ y g, y + 128 ≤ 516 → (∀ t, t < 128 → rd out (y + t) = F u g t) → (slice (splice out 516 sig) y 128).toList =
        tab 128 fun k => (s.S[k]?.map fun i => g (D.partySlot i)).getD 0 := fun y g hy p => by
      rw [slice_splice_out (by omega), toList_slice_map (by omega), tab]
      refine List.map_congr_left fun t ht => ?_
      rw [p t (List.mem_range.1 ht), hF, e]
      split
      · next c => rw [List.getElem?_eq_getElem c, (H.mem c).2.2]; rfl
      · rw [List.getElem?_eq_none (by omega)]; rfl
    have last : (slice (splice out 516 sig) 516 (4627 * rd st 5)).toList = D.sig := by
      by_cases c : D.sig = []
      · rw [n5, bit_neg (not_not_intro c), slice_zero, c]
      · rw [n5, bit_pos c, slice_splice_same sg (by omega), Z.2 c]
    refine ⟨b5, ?_⟩
    rw [toList_slice_add, Nat.zero_add, last, show 516 = 4 + 128 + 128 + 128 + 128 from rfl, toList_slice_add, toList_slice_add, toList_slice_add,
      toList_slice_add, slice_splice_out (by omega), inv.1]
    exact congrArg (· ++ D.sig) (congr (congrArg _ (congr (congrArg _ (congr (congrArg _ (congrArg _ (row 4 _ (by omega) fun t ht => (inv.2 t ht).1)))
      (row 132 _ (by omega) fun t ht => (inv.2 t ht).2.1))) (row 260 _ (by omega) fun t ht => (inv.2 t ht).2.2.1)))
      (row 388 _ (by omega) fun t ht => (inv.2 t ht).2.2.2))
end Threshold.RPf
