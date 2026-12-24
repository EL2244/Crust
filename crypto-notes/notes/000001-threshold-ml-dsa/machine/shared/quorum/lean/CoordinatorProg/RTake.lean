import CoordinatorProg.RAnswer
import CoordinatorProg.RUnseal
import MoulinProg.OTags
/-! The entry take. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
theorem ta_said {v : Place} (H : Hd o s hd) (g : Sat s v h a) (hk : k = 3 ∨ k = 4) :
    j_move.Does O [128 * k, 128, 128] [a] fun _ out => Sat s v { h with said := upd h.said (k - 2) h.gave } (out 0) := by
  have sa := g.data.size
  have w := H.ok
  have l : (slice a 128 128).toList.length = 128 := length_toList'.trans (size_slice (by omega))
  have m := move_spec O (dst := 128 * k) (Has.of_slice (a := a) (o := 128) (n := 128) rfl (by omega)) g.bnd (by omega) (by omega) (by omega)
  rw [l] at m
  refine m.mono fun _ out ⟨x1, x2, x3⟩ => ta_marks (ps := h.pass) (tk := h.tick) H g x1.1 x2 (fun z hz => x1.2 z (by omega)) (fun j hj => ?_)
    (fun j hj => (g.data.pass j hj).keep H fun z _ _ => x1.2 z (by omega)) fun j hj u hu => (g.data.tick j hj u hu).keep fun z _ _ => x1.2 z (by omega)
  by_cases e : j = k - 2
  · intro u hu
    rw [show 256 + 128 * j = 128 * k by omega, x3.get (by omega), getD_toList, rd_slice_lt (by omega), g.data.gave u hu]
    exact bit_same (by simp only [e, upd, if_true])
  · simp only [upd, if_neg e]
    exact (g.data.said j hj).keep H fun z _ _ => x1.2 z (by omega)
theorem answer_spec (T : Tied O o) (H : Hd o s hd) (g : Sat s (s.at i) h a) (bb : Bnd b 256) (hi : i < s.S.length) (hg : k = D.chalIx ∧ k ≤ 8)
    (hx : x.size = 64 ∧ Bnd x 256 ∧ x.toList = sumU s D (s.at i)) (op : h.opn ≠ 0) : r_answer.Does O [i, k] [a, hd, b, x] fun _ out =>
      Sat s (s.at i) (answer o s D { h with opn := 0 } (s.at i) h.opn b.toList) (out 0) := by
  have sa := g.data.size
  have ba := g.bnd
  have w := H.ok
  have sh := H.size
  have bh := H.bnd
  have sx := hx.1
  have n4 := H.nums.2.2.2.2.1
  have n0 := g.flags.nums.1
  have G := ta_opn H g
  have c5 : h.opn = 5 → ({ h with opn := 0 } : PartySlot).chk < 3 := fun e => g.ok.chk (.inl e)
  have c4 : h.opn = 4 → ({ h with opn := 0 } : PartySlot).opn = 0 ∧ ({ h with opn := 0 } : PartySlot).m3 = [] := fun e => ⟨rfl, g.ok.four.2 (g.ok.four.1 e)⟩
  generalize ({ h with opn := 0 } : PartySlot) = Y at G c5 c4 ⊢
  generalize h.opn = c at n0 c5 c4 op ⊢
  clear g
  have gk := hg
  have bad := G.name H
  vc_start
  vc_step 3
  obtain rfl : g = s.S.length - 1 := by omega
  vc_split
  · have e : b.toList = [] := nil_of_size hc
    rw [e, answer, if_pos rfl]
    vc_split
    · vc_call ta_said O H G hc
      vc
      rw [if_pos hc]; exact h_j_move
    · rw [if_neg hc]
      vc
      · rw [decide_eq_true hc, Bool.or_true]; exact ta_ended H (ta_late H G)
      · rw [decide_eq_false hc, Bool.or_false]; exact ta_late H G
  have nn : b.toList ≠ [] := fun e => hc (size_of_toList e)
  have ne : b.size ≠ 0 := hc
  vc_split
  · subst hc
    rw [answer, if_neg nn, if_pos rfl, length_toList']
    vc_split
    · vc
      rw [if_pos hc]; exact ta_m1 H G hc bb
    · vc
      rw [if_neg hc]; exact bad
  have k1 := hc
  vc_split
  · subst hc
    vc_call unsealed_spec O H T G bb hx hi
    vc
    rw [answer, if_neg nn, if_neg (by decide), if_pos rfl]; exact h_r_unsealed
  have k2 := hc
  vc_split
  · subst hc
    vc_call second_spec O (D := D) H G bb ne
    vc
    exact h_r_second
  have k3 := hc
  vc_split
  · subst hc
    vc_call third_spec O (D := D) H G bb ne (c4 rfl)
    vc
    exact h_r_third
  have k4 := hc
  vc_split
  · subst hc
    vc_split
    · vc_call checked_spec O (D := D) H G bb ne hi (c5 rfl) hc
      vc
      exact h_r_checked
    · vc
      unfold answer
      simp only [nn, if_false, Nat.reduceEqDiff, if_true, length_toList', ne_eq, hc, not_false_eq_true]
      exact bad
  · vc_call locked_spec O H G bb ne T gk
    vc
    unfold answer at h_r_locked ⊢
    simp only [nn, if_false, Nat.reduceEqDiff, k1, k2, k3, k4, hc] at h_r_locked ⊢
    exact h_r_locked
theorem ta_put (W : Whole o s D pub sec) {v : Place} (S : PartySlots s (D.put v h) b) : Whole o s (D.put v h) pub b :=
  ⟨W.fix, ⟨W.st.size, W.st.bnd, W.st.nums, W.st.chalIx, W.st.known⟩, W.pc, W.ks, W.sig, W.cb, S⟩
theorem take_gives (T : Tied O o) {y : Option (Sheet × PhaseCoord)} (K : Keep o y pub sec) (ba : Bnd a 256) (hm : m.toList = [k]) (hk : k < 256) (c d : Vec) :
    r_take.Gives O [pub, sec, a, m, c, d] (Ran [] (Keep o (y.map fun y => (y.1, take o y.1 y.2 (y.1.at k) a.toList)))) := by
  have sm : m.size = 1 := size_of_toList hm
  have m0 : rd m 0 = k := rd_of_toList hm
  cases y with
  | none =>
    obtain ⟨sp, p0⟩ := K
    vc_start
    vc_step 1
    vc_split
    · omega
    · vc
      exact ⟨pub, sec, by simp [slice_zero], sp, p0⟩
  | some y =>
    obtain ⟨s, D⟩ := y
    have W : Whole o s D pub sec := K
    have H := W.fix.hd
    have w := H.ok
    have sp := W.fix.size
    obtain ⟨ss, bs, S⟩ := W.partySlots
    have p0 : rd pub 0 = 1 := (W.fix.rd (by decide)).trans H.nums.1
    have p4 : rd pub 4 = s.S.length := (W.fix.rd (by decide)).trans H.nums.2.2.2.2.1
    have g0 : rd pub 512 = D.chalIx := (rd_slice_lt (o := 512) (j := 0) (by decide)).symm.trans W.st.nums.1
    have g4 : rd pub 516 = D.over.toNat := (rd_slice_lt (o := 512) (j := 4) (by decide)).symm.trans W.st.nums.2.2.2.2.1
    have same : ∀ {E}, E = D → Ran [] (Keep o (some (s, E))) [.commit (pub.toList, sec.toList), .reply [] []] := fun e => ⟨_, _, rfl, e ▸ W⟩
    simp only [Option.map_some]
    vc_start
    vc_step 1
    vc_split
    · have lt : k < s.S.length := by omega
      have ov : D.over = false := by have := hc.2; rw [g4] at this; revert this; cases D.over <;> simp
      have g := S k lt
      have f0 : rd sec (262144 * k) = (D.partySlot (s.at k)).opn := (partySlot_rd (t := 0) (by decide)).trans g.flags.nums.1
      have f5 : rd sec (262144 * k + 5) = (D.partySlot (s.at k)).named.toNat := (partySlot_rd (by decide)).trans g.flags.bits.1
      vc_split
      · have op : (D.partySlot (s.at k)).opn ≠ 0 := f0 ▸ hc.1
        have nm : (D.partySlot (s.at k)).named = false := by have := hc.2; rw [f5] at this; revert this; cases (D.partySlot (s.at k)).named <;> simp
        vc_call sumu_spec O H W.partySlots (x := Lang.zeros 64) size_zeros lt
        vc_call answer_spec O T (a := slice sec (262144 * k) 262144) H g ba lt ⟨g0, g0 ▸ W.st.chalIx.1⟩ ⟨h_r_sumu.1, h_r_sumu.2.1, h_r_sumu.2.2.1⟩ op
        vc
        rw [take, if_neg (by simp [ov, nm, op, (H.mem lt).1])]
        exact ⟨_, _, by simp [slice_zero], ta_put W (W.partySlots.splice H lt h_r_answer)⟩
      · vc
        refine Eq.mp (by simp [slice_zero]) (same (E := take o s D (s.at k) a.toList) (if_pos (.inr (.inr ?_))))
        rw [f0, f5] at hc
        revert hc; cases (D.partySlot (s.at k)).named <;> simp
    · vc
      refine Eq.mp (by simp [slice_zero]) (same (E := take o s D (s.at k) a.toList) (if_pos ?_))
      by_cases lt : k < s.S.length
      · refine .inl ?_
        rw [g4] at hc
        revert hc; cases D.over <;> simp [p0, p4, lt]
      · exact .inr (.inl (H.far (by omega)))
end Threshold.RPf
