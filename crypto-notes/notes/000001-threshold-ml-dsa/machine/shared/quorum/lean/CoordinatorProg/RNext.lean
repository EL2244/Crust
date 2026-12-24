import CoordinatorProg.RThink
import CoordinatorProg.RWave
/-! The entry next. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

theorem Fix.keep (F : Fix o s pub) (sz : b.size = pub.size) (e : ∀ z, z < 512 ∨ (8192 ≤ z ∧ z < 65536) → Lang.rd b z = Lang.rd pub z) : Fix o s b := by
  have c : ∀ y n, y + n ≤ 512 ∨ (8192 ≤ y ∧ y + n ≤ 65536) → slice b y n = slice pub y n := fun y n h =>
    slice_congr sz fun t ht => e _ (by omega)
  have n3 := F.hd.ok.2.2.2.2
  refine ⟨sz.trans F.size, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [c _ _ (by omega)]
  · exact F.hd
  · exact F.pk
  · exact F.w j hj
  · exact F.yp j hj
attribute [local irreducible] think wave next report in
theorem next_gives (T : Tied O o) {y : Option (Sheet × PhaseCoord)} (K : Keep o y pub sec) (ha : a.toList = [k]) (hk : k < 256) (c d e : Vec) :
    let z := y.map fun y => (y.1, next o y.1 y.2 (k = 1))
    r_next.Gives O [pub, sec, a, c, d, e] (Ran (z.elim [0, 0, 1] fun z => report z.1 z.2) (Keep o z)) := by
  have sa : a.size = 1 := size_of_toList ha
  have ra : rd a 0 = k := rd_of_toList ha
  cases y with
  | none =>
    obtain ⟨sp, p0⟩ := K
    dsimp only [Option.map, Option.elim]
    vc_start
    vc_split
    · vc
      refine ⟨pub, sec, ?_, sp, p0⟩
      rw [toList_slice_map (by simp)]
      simp [List.range_succ, rd_wr, rd_zeros]
    · omega
  | some y =>
    obtain ⟨s, D⟩ := y
    have W : Whole o s D pub sec := K
    dsimp only [Option.map, Option.elim]
    have sp := W.fix.size
    have ss := W.partySlots.1
    have p0 : rd pub 0 = 1 := (W.fix.rd (by omega)).trans W.fix.hd.nums.1
    have ov := (tw_bool ((rd_slice_lt (a := pub) (o := 512) (n := 16) (j := 4) (by omega)).symm.trans W.st.nums.2.2.2.2.1)).1
    vc_start
    vc_split
    · omega
    vc_step 1
    vc_cut Whole o s (next o s D (k = 1)) pub sec
    · vc_split
      · vc_step 5
        vc_call think_spec O T W.fix W.partySlots W.st W.cb W.pc W.ks W.sig
        obtain ⟨S1, G1, L1, P1, K1, Z1⟩ := h_r_think
        vc_call wave_spec O W.fix.hd S1 G1 (k := k)
        obtain ⟨u1, u2, u3⟩ := wave_same (s := s) (D := think o s D) (k = 1)
        vc
        rw [next_eq, if_neg (ov.1 hc)]
        refine ⟨W.fix.keep (by simp) fun z hz => by simp (disch := omega) only [rd_splice_out], ?_, ?_, ?_, ?_, ?_, h_r_wave.1⟩ <;>
          simp (disch := first | omega | (simp only [size_splice]; omega)) only [slice_splice_out, slice_splice_same]
        · exact h_r_wave.2
        · exact P1.of u2
        · exact K1.of (congrFun u1 0) u2
        · exact Z1.of u3
        · exact L1.of u1
      · vc
        rw [next_eq, if_pos (Classical.not_not.1 (mt ov.2 hc))]; exact W
    · have p4 : rd pub 4 = s.S.length := (hcut.fix.rd (by omega)).trans hcut.fix.hd.nums.2.2.2.2.1
      vc_call fun u h => report_spec O hcut.fix.hd hcut.partySlots hcut.st hcut.sig (u := u) h rfl
      rw [rd_slice_lt (by omega)] at h_r_report
      have : rd pub 517 ≤ 1 := h_r_report.1
      vc
      exact ⟨pub, sec, by rw [hl, h_r_report.2], hcut⟩
end Threshold.RPf
