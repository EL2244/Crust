import Coordinator.JLaid
import Coordinator.JStayB
import Moulin.Fits
import Moulin.JBytes
/-! The layout of the stores of the programs. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot Vec
open MM hiding upd
open E2E.RO Fields Spec Classical Lang JPf
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem num_cut (a : Bytes) (x n : Nat) : num (cut a x n) = Num.le a x n := fold_le a n x
theorem num_at {a : Bytes} {x y n v : Nat} (h : Num.le a x n = v) (e : y = x) : num (cut a y n) = v := e ▸ (num_cut ..).trans h
theorem cut_words {a : Bytes} (hb : IsBytes a) (o : Nat) : ∀ n, o + 4 * n ≤ a.length →
    cut a o (4 * n) = (tab n fun m => Moulin.le 4 (Num.le a (o + 4 * m) 4)).flatten
  | 0, _ => by simp [cut, tab]
  | n + 1, h => by
    have l : (cut a (o + 4 * n) 4).length = 4 := by rw [cut, List.length_take, List.length_drop]; omega
    have e := le_num (b := cut a (o + 4 * n) 4) fun x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    rw [l, num_cut] at e
    rw [tab_snoc, List.flatten_append, ← cut_words hb o n (by omega), List.flatten_singleton, e, Nat.mul_succ, cut, cut, cut, List.take_add,
      List.drop_drop]
theorem get_rd {a : Vec} {n : Nat} (h : n < a.size) : a.toList[n]? = some (rd a n) := by
  have l : n < a.toList.length := by rw [length_toList']; exact h
  rw [← getD_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]; rfl
theorem lay_up {W U o Q rid} {pub sec : Vec} (h : JPf.Up W U o Q rid pub sec) : ∃ cs k, Lay o U Q (pub.toList, sec.toList) rid cs k := by
  obtain ⟨s4, lv, ky, rdy⟩ := h
  obtain ⟨b, cs, k, ec, lc, ek, sh, hw, hx⟩ := rdy.batch
  obtain ⟨k', _, ek', -, -, hpk⟩ := s4.key
  cases ek.symm.trans ek'
  have ad := s4.base.adm
  have K : Q.hd.K = 32 := (ad.ok.K_ok b).1
  have K' : (U.par Q.hd).K = 32 := K
  have kd : (U.par Q.hd).kind = .batch := b
  have sp := s4.base.size
  have bp := s4.base.bnd.1
  have y : ∀ z : Y, (bytesOf z).length = 64 := fun z => by simp [bytesOf]
  have tu : kitAt (U.par Q.hd) = 1679360 := by simp only [kitAt, outP, outQ, kd, K']
  have ex : extAt (U.par Q.hd) = 1836800 := by simp only [extAt, tu, Par.T, nKit]
  refine ⟨cs, k, ⟨b, ec, lc, ky.rid_eq.1, ek, s4.batch.2, ad.desc b, ad.who.2.trans (if_neg fun c => by rw [b] at c; cases c.1)⟩,
    ⟨by rw [← hpk, toList_slice]; rfl, ?_, ?_, fun a ha => ?_⟩, sh.valid.1.2, ⟨fun c hc => ?_, fun c hc l => ?_⟩, fun j hj ne => ?_, rdy.priv,
    (get_rd (a := sec) (by omega)).trans (congrArg some lv.alive.2), ?_,
    fun c hc l => ?_, fun p hp => ?_, fun p hp ov => ?_⟩
  · have := (Has.append.2 ⟨ky.rid_eq.2, by rw [y]; exact ky.th⟩).2
    rwa [List.length_append, y, y] at this
  · have pa := s4.base.hdr.toParams
    have e7 : rd pub 8743 = (U.par Q.hd).S.length := (rd_hdOf (n := 7) (by omega)).symm.trans pa.par.2.2.2.2.2.2.1
    have pl := pa.places
    have l := pl.1
    rw [pa.size] at l
    rw [hdOf, Has.shift (by omega) l, Par.places, List.map_append] at pl
    have := (Has.append.1 pl).1.2
    rw [List.length_map] at this
    show cut pub.toList 8752 (pub.toList.getD 8743 0) = _
    rw [getD_toList, e7]; exact this
  · have l := hw.1
    rw [K] at l hw
    show cut pub.toList _ (4 * 2048) = _
    rw [cut_words (fun _ hx => bp.mem hx) _ 2048 (by rw [length_toList']; omega)]
    refine congrArg List.flatten (List.map_congr_left fun m hm => ?_)
    have hm := List.mem_range.1 hm
    have := hw.2 (2048 * a + m) (by omega)
    dsimp only at this
    rw [show (2048 * a + m) / 2048 = a by omega, show (2048 * a + m) % 2048 = m by omega] at this
    rw [← this, show 139552 + 8192 * a + 4 * m = 108800 + 30752 + 4 * (2048 * a + m) by omega]
  · show pub.toList[17408 + c]? = _
    rw [get_rd (by omega), sh.codes c hc]; rfl
  · have := sh.apart.range c hc
    unfold Par.nph nPh
    omega
  · rw [← ky.pk j (List.mem_append_left _ hj) ne]
    have := j.isLt
    exact cut_keep (b := sec) (by rw [size_ksOf sp.2]; omega) (by omega) fun n hn => (rd_ksOf (by omega)).symm
  · have := lv.share (by rw [b]; nofun) s4.batch.2
    exact ⟨fun n hn => (num_cut ..).trans (this.1.2 n hn), fun n hn => (num_cut ..).trans (this.2.2 n hn)⟩
  · have := rdy.atts (c % 32) (.inl ⟨c, hc, l, rfl⟩)
    unfold Att at this
    rw [K] at this
    exact ⟨fun n hn => num_at (this.1.2 n hn) (by omega), fun n hn => num_at (this.2.2 n hn) (by omega)⟩
  · obtain ⟨a1, a2⟩ := hx p (.inl hp)
    unfold JPf.Ext xs at a1
    rw [ex] at a1
    refine ⟨fun e he => num_at (a1.2 e he) (by omega), fun j t hj ht n hn => ?_⟩
    have := a2 j t hj ht
    unfold NonceKit at this
    rw [tu] at this
    exact num_at (this.2 n hn) (by omega)
  · show pub.toList.getD _ 0 = 0 ∨ pub.toList[18433 + 256 * pub.toList.getD _ 0]? = some 1
    rw [getD_toList]
    refine (sh.index.2 p hp).imp_right fun ⟨φ, m, e⟩ => ?_
    obtain ⟨t, a⟩ := List.getElem?_of_mem m
    have l := (sh.place (Nat.le_of_eq K) ⟨sp.1, bp⟩ a).2.1
    rw [← e, sh.index.1 t φ a, get_rd (by omega), show 18433 + 256 * (t + 1) = JPf.entry t + 1 by unfold JPf.entry; omega, (sh.phases.2 t φ a).over, ov φ m e]
    rfl
theorem up_of {W U o Q} {z : Store} (h : JPf.Rep eng W U o (some Q) z) (h4 : z.1.head? = some 4) (d : Q.dead = false) :
    ∃ rid, JPf.Up W U o Q rid z.1.toArray z.2.toArray := by
  obtain ⟨s4, ⟨lv, rid, ky, rdy⟩ | ⟨dd, -⟩⟩ := State.four (show State eng W U o Q z.1.toArray z.2.toArray from h) (head_four.1 h4)
  · exact ⟨rid, s4, lv, ky, rdy⟩
  · rw [d] at dd; cases dd
attribute [local irreducible] JCode.entry in
theorem laid : Laid JCode.entry (JPf.Rep JPf.eng) where
  lay W U o Q z h h4 d := let ⟨rid, u⟩ := up_of h h4 d; ⟨rid, lay_up u⟩
  mute W U o Q z h h4 e he inp msg := by
    have i := State.idle (show State eng W U o Q z.1.toArray z.2.toArray from h) (fun c => h4 (head_four.2 c)) inp msg
    simp only [online, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact i.1.1
    · exact i.1.2
    · exact i.2.1
    · exact i.2.2
  dead W U o x z h h4 al := by
    cases x with
    | none =>
      have e : z.1.headD 0 = 0 := h.1
      rw [List.headD_eq_head?_getD, h4] at e
      cases e
    | some Q =>
      obtain ⟨s4, ⟨lv, -⟩ | ⟨-, a, -⟩⟩ := State.four (show State eng W U o Q z.1.toArray z.2.toArray from h) (head_four.1 h4)
      · exact ⟨Q, rfl, lv.alive.1⟩
      · rw [← getD_toList, List.getD_eq_getElem?_getD, List.toList_toArray, al] at a
        cases a
  stays W U O o T e he inp msg Q z bi bm h h4 al := by
    have d : Q.dead = false := Bool.eq_false_iff.2 fun c => by rw [over_of_dead c] at al; exact absurd (c.symm.trans al) nofun
    obtain ⟨rid, u⟩ := up_of h h4 d
    have m : (JCode.entry e).Gives O [z.1.toArray, z.2.toArray, inp.toArray, msg.toArray, #[], #[]] Four := by
      simp only [online, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> unfold JCode.entry
      · exact begin_four O T u (bndOf bi) (bndOf bm)
      · exact assist_four O T u (bndOf bi) (bndOf bm)
      · exact phase_four O T u (bndOf bi)
      · exact free_four O T u (bndOf bi) al
    obtain ⟨s, a, b⟩ := Proc.Gives.marks (ins := [z.1, z.2, inp, msg, [], []]) (entry_fits ..) m
    rw [a]; exact b
end Threshold.Moulin.Out
