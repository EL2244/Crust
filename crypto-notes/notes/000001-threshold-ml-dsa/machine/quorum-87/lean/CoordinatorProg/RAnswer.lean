import CoordinatorProg.RSeal
import CoordinatorProg.RAnswerA
/-! Answers to replies, check and free. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
theorem ta_raw {A B : Vec} {t : Nat → Bytes} {G : Nat → Prop} (H : Hd o s hd) (hi : i < s.S.length) (sa : A.size = 262144) (ba : Bnd A 256)
    (bb : Bnd B 256) (sb : B.size = 32 * (s.S.length - 1)) (c4 : rd A 4 = j) (c3 : j < 3) (gv : ∀ y, y < s.S.length → rd A (128 + y) = bit (G y)) (gi : ¬ G i)
    (et : ∀ y, t y = (slice B (32 * s.slot (s.at i) (s.at y)) 32).toList) : r_checked.Does O [i] [A, hd, B] fun _ out => (out 0).size = A.size ∧
      Bnd (out 0) 256 ∧ (∀ z, ¬ (640 + 128 * j ≤ z ∧ z < 768 + 128 * j ∨ 1024 + 128 * j ≤ z ∧ z < 1152 + 128 * j ∨
        106496 + 4096 * j ≤ z ∧ z < 110592 + 4096 * j) → rd (out 0) z = rd A z) ∧ ∀ y, y < s.S.length →
      rd (out 0) (1024 + 128 * j + y) = (if G y ∧ t y = Out.zeros 32 then 1 else rd A (1024 + 128 * j + y)) ∧
      rd (out 0) (640 + 128 * j + y) = (if G y ∧ t y ≠ Out.zeros 32 then 1 else rd A (640 + 128 * j + y)) ∧
      ∀ e, e < 32 → rd (out 0) (106496 + 4096 * j + 32 * y + e) = if G y then (t y).getD e 0 else rd A (106496 + 4096 * j + 32 * y + e) := by
  have w := H.ok
  have sh := H.size
  have bh := H.bnd
  have n4 := H.nums.2.2.2.2.1
  vc_start
  vc_step 1
  vc_for Bnd h 256 ∧ (∀ z, ¬ (640 + 128 * j ≤ z ∧ z < 640 + 128 * j + u ∨ 1024 + 128 * j ≤ z ∧ z < 1024 + 128 * j + u ∨
      106496 + 4096 * j ≤ z ∧ z < 106496 + 4096 * j + 32 * u) → rd h z = rd A z) ∧ ∀ y, y < u →
      rd h (1024 + 128 * j + y) = (if G y ∧ t y = Out.zeros 32 then 1 else rd A (1024 + 128 * j + y)) ∧
      rd h (640 + 128 * j + y) = (if G y ∧ t y ≠ Out.zeros 32 then 1 else rd A (640 + 128 * j + y)) ∧
      ∀ e, e < 32 → rd h (106496 + 4096 * j + 32 * y + e) = if G y then (t y).getD e 0 else rd A (106496 + 4096 * j + 32 * y + e)
  · exact ⟨ba, fun _ _ => rfl, nofun⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have hu : u < s.S.length := by omega
    have e0 : rd h (128 + u) = bit (G u) := (i2 _ (by omega)).trans (gv u hu)
    vc_split
    · have gu : G u := bit_eq_one.1 (e0 ▸ hc)
      have ne : u ≠ i := fun e => gi (e ▸ gu)
      vc_call slot_spec O H hu hi ne
      obtain ⟨q1, q2⟩ := h_r_slot
      vc_step 1
      have ey : (slice B y 32).toList = t u := by rw [et, hy, q1]
      have sy : (slice B y 32).size = 32 := size_slice (by omega)
      vc_call nil_spec O (a := slice B y 32) bb.slice
      rw [ey, sy] at h_r_nil
      have fin : ∀ p, p = 1024 + 128 * j + u ∧ t u = Out.zeros 32 ∨ p = 640 + 128 * j + u ∧ t u ≠ Out.zeros 32 →
          let N := splice (wr h p 1) (106496 + 4096 * j + 32 * u) (slice B y 32)
          Bnd N 256 ∧ (∀ z, ¬ (640 + 128 * j ≤ z ∧ z < 640 + 128 * j + (u + 1) ∨ 1024 + 128 * j ≤ z ∧ z < 1024 + 128 * j + (u + 1) ∨
            106496 + 4096 * j ≤ z ∧ z < 106496 + 4096 * j + 32 * (u + 1)) → rd N z = rd A z) ∧ ∀ y, y < u + 1 →
          rd N (1024 + 128 * j + y) = (if G y ∧ t y = Out.zeros 32 then 1 else rd A (1024 + 128 * j + y)) ∧
          rd N (640 + 128 * j + y) = (if G y ∧ t y ≠ Out.zeros 32 then 1 else rd A (640 + 128 * j + y)) ∧
          ∀ e, e < 32 → rd N (106496 + 4096 * j + 32 * y + e) = if G y then (t y).getD e 0 else rd A (106496 + 4096 * j + 32 * y + e) := fun p hp => by
        have pp : p = 1024 + 128 * j + u ∨ p = 640 + 128 * j + u := hp.imp (·.1) (·.1)
        refine ⟨(i1.wr (by decide)).splice bb.slice, fun z hz => ?_, fun v hv => ?_⟩
        · rw [rd_splice_out (by omega), rd_wr_ne (by omega)]; exact i2 z (by omega)
        by_cases c : v = u
        · subst c
          rw [rd_splice_out (by omega), rd_splice_out (by omega)]
          refine ⟨?_, ?_, fun e he => by rw [rd_splice_add (by omega) (by simp; omega), if_pos gu, ← ey, getD_toList]⟩
          · rcases hp with ⟨rfl, z⟩ | ⟨rfl, z⟩
            · rw [rd_wr_same (by omega), if_pos ⟨gu, z⟩]
            · rw [rd_wr_ne (by omega), if_neg fun c => z c.2]; exact i2 _ (by omega)
          · rcases hp with ⟨rfl, z⟩ | ⟨rfl, z⟩
            · rw [rd_wr_ne (by omega), if_neg fun c => c.2 z]; exact i2 _ (by omega)
            · rw [rd_wr_same (by omega), if_pos ⟨gu, z⟩]
        · obtain ⟨x1, x2, x3⟩ := i3 v (by omega)
          rw [rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]
          exact ⟨x1, x2, fun e he => by rw [rd_splice_out (by omega), rd_wr_ne (by omega)]; exact x3 e he⟩
      vc_split
      · vc
        exact fin _ (.inl ⟨rfl, bit_eq_one.1 (h_r_nil ▸ hc)⟩)
      · vc
        exact fin _ (.inr ⟨rfl, fun z => hc (h_r_nil.trans (bit_pos z))⟩)
    · vc
      have gu : ¬ G u := fun z => hc (e0.trans (bit_pos z))
      refine ⟨i1, fun z hz => i2 z (by omega), fun v hv => ?_⟩
      by_cases c : v = u
      · subst c
        rw [if_neg fun c => gu c.1, if_neg fun c => gu c.1]
        exact ⟨i2 _ (by omega), i2 _ (by omega), fun e he => by rw [if_neg gu]; exact i2 _ (by omega)⟩
      · exact i3 v (by omega)
  · vc
    exact ⟨by omega, inv.1, fun z hz => inv.2.1 z (by omega), fun y hy => inv.2.2 y (by omega)⟩
theorem ta_or {p r : Bool} {c : Prop} {_ : Decidable c} {_ : Decidable (r = true ∧ c)} {_ : Decidable (p = true)} {_ : Decidable ((p || (r && decide c)) = true)} :
    (if r = true ∧ c then 1 else bit (p = true)) = bit ((p || (r && decide c)) = true) := by
  cases p <;> cases r <;> by_cases e : c <;> simp [bit, e]
variable (H : Hd o s hd) (g : Sat s (s.at i) h a) (bb : Bnd b 256) (ne : b.size ≠ 0)
include H g bb ne
theorem checked_spec (hi : i < s.S.length) (c : h.chk < 3) (sb : b.size = 32 * (s.S.length - 1)) :
    r_checked.Does O [i] [a, hd, b] fun _ out => Sat s (s.at i) (answer o s D h (s.at i) 5 b.toList) (out 0) := by
  have nn : b.toList ≠ [] := fun e => ne (size_of_toList e)
  have w := H.ok
  unfold answer
  simp only [nn, if_false, Nat.reduceEqDiff, if_true, length_toList', sb, ne_eq, not_true_eq_false]
  refine (ta_raw O (t := fun y => cut b.toList (32 * s.slot (s.at i) (s.at y)) 32) H hi g.data.size g.bnd bb sb g.flags.nums.2.2.2.2.1 c g.data.gave
    (fun e => nomatch g.ok.own.symm.trans e) fun y => toList_slice.symm).mono fun _ out ⟨x1, x2, x3, x4⟩ =>
    ta_marks H g x1 x2 (fun z hz => x3 z (by omega)) (fun k hk => ?_) (fun k hk => ?_) fun k hk u hu => ?_
  · by_cases e : k = 3 + h.chk
    · intro u hu
      have y := g.data.said k hk u hu
      rw [show 256 + 128 * k = 640 + 128 * h.chk by omega] at y ⊢
      rw [(x4 u hu).2.1, y]
      simp only [e, upd, if_true]
      exact ta_or
    · simp only [upd, if_neg e]
      exact (g.data.said k hk).keep H fun z _ _ => x3 z (by omega)
  · by_cases e : k = h.chk
    · intro u hu
      subst e
      rw [(x4 u hu).1, g.data.pass _ hk u hu]
      simp only [upd, if_true]
      exact ta_or
    · simp only [upd, if_neg e]
      exact (g.data.pass k hk).keep H fun z _ _ => x3 z (by omega)
  · by_cases e : k = h.chk
    · intro t ht
      subst e
      rw [(x4 u hu).2.2 t ht, g.data.tick _ hk u hu t ht]
      simp only [upd, if_true]
      split <;> rfl
    · simp only [upd, if_neg e]
      exact (g.data.tick k hk u hu).keep fun z _ _ => x3 z (by omega)
theorem second_spec : r_second.Does O [] [a, hd, b] fun _ out => Sat s (s.at i) (answer o s D h (s.at i) 3 b.toList) (out 0) := by
  have nn : b.toList ≠ [] := fun e => ne (size_of_toList e)
  have sa := g.data.size
  have ba := g.bnd
  have w := H.ok
  have sh := H.size
  have bh := H.bnd
  obtain ⟨-, -, -, -, n4, n5, -⟩ := H.nums
  have lz : lenZ Fields.P (2 * s.n) = 9 * s.n := by rw [lenZ_P, lenP]; omega
  have bad := g.name H
  have good := fun e le y sy by' wy => ta_tags (k := 1) (b := slice b (9 * s.n) (32 * (s.S.length - 1))) H
    (ta_ent (k := 1) (e := e) (b := y) H g (by decide) le nofun sy by' wy) (by decide)
  unfold answer
  simp only [nn, if_false, Nat.reduceEqDiff, if_true, length_toList']
  generalize h.name = Y at bad ⊢
  vc_start
  vc_step 3
  obtain rfl : n = s.n := by omega
  obtain rfl : g = s.S.length - 1 := by omega
  vc_cut ok = bit (b.size = 9 * s.n + 32 * (s.S.length - 1) ∧ ∃ l : List FP, l.length = 2 * s.n ∧ encZ l = b.toList.take (9 * s.n))
  · vc_split
    · vc_call valid_spec O Md.P (s := slice b 0 (9 * s.n)) (n := 2 * s.n) (by rw [lz]; exact size_slice (by omega)) bb.slice (by omega)
      vc
      rw [h_j_valid, toList_slice_zero]
      exact bit_congr ⟨fun z => ⟨hc, z⟩, (·.2)⟩
    · vc
      exact (bit_neg fun z => hc z.1).symm
  · vc_split
    · obtain ⟨sb, ex⟩ := bit_eq_one.1 (hcut ▸ hc)
      obtain ⟨e, e1, e2, e3⟩ := ta_read ex
      vc_call unpackw_spec O Md.P (a := slice a 2688 (16 * s.n)) (s := slice b 0 (9 * s.n)) (n := 2 * s.n) (l := e) (by rw [size_slice (by omega)]; omega)
        ba.slice (by rw [lz]; exact size_slice (by omega)) (by omega) (by rw [toList_slice_zero, e3]; exact List.prefix_refl _) (by omega)
      vc
      simp only [e1, if_pos sb]
      have r := good e e2 _ h_j_unpackw.1 h_j_unpackw.2.1 h_j_unpackw.2.2 (size_slice (by omega)) bb.slice
      rw [toList_slice, List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)] at r
      exact r
    · vc
      split
      · next e e1 =>
        rw [if_neg fun sb => hc (hcut.trans (bit_pos ⟨sb, Classical.byContradiction fun z => by rw [ta_none z] at e1; cases e1⟩))]
        exact bad
      · exact bad
theorem third_spec (e : h.opn = 0 ∧ h.m3 = []) :
    r_third.Does O [] [a, hd, b] fun _ out => Sat s (s.at i) (answer o s D h (s.at i) 4 b.toList) (out 0) := by
  have nn : b.toList ≠ [] := fun e => ne (size_of_toList e)
  have sa := g.data.size
  have ba := g.bnd
  have w := H.ok
  have sh := H.size
  have bh := H.bnd
  have n5 := H.nums.2.2.2.2.2.1
  have n3 := g.flags.nums.2.2.2.1
  have lk := g.ok.lk
  obtain ⟨z1, z2, z3, -, -, z4⟩ := H.sizes
  have z5 := z4 h.lk (2 * s.n) lk (by omega)
  have bad := g.name H
  have good := fun c le y sy by' wy => ta_m3 (b := b) H
    (ta_ent (k := 2) (e := c) (b := y) H g (by decide) le (fun _ => by rw [e.1]; decide) sy by' wy) ⟨e.2, by simp [upd]⟩
  dsimp only at good
  have L := lockat_spec O H (g := 2 * s.n) lk (by omega)
  unfold answer
  simp only [nn, if_false, Nat.reduceEqDiff, if_true, length_toList']
  generalize h.name = Y at bad ⊢
  vc_start
  vc_call part_spec O H
  subst h_r_part
  vc_call JPf.j_lenp.spec O s.part (by omega)
  subst h_j_lenp
  vc_call Does.args O L _ _ (by rw [n3, n5]) rfl
  rw [← h_r_lockat] at z5 ⊢
  vc_step 1
  vc_cut ok = bit (b.size = m ∧ ∃ l : List FP, l.length = s.part ∧ encZ l = b.toList.take (lenP s.part))
  · vc_split
    · vc_call valid_spec O Md.P (s := slice b 0 (lenP s.part)) (n := s.part) (by rw [lenZ_P]; exact size_slice (by omega)) bb.slice (by omega)
      vc
      rw [h_j_valid, toList_slice_zero]
      exact bit_congr ⟨fun z => ⟨hc, z⟩, (·.2)⟩
    · vc
      exact (bit_neg fun z => hc z.1).symm
  · vc_split
    · obtain ⟨sb, ex⟩ := bit_eq_one.1 (hcut ▸ hc)
      obtain ⟨c, e1, e2, e3⟩ := ta_read ex
      vc_call unpackw_spec O Md.P (a := slice a 4096 (8 * s.part)) (s := slice b 0 (lenP s.part)) (n := s.part) (l := c) (size_slice (by omega))
        ba.slice (by rw [lenZ_P]; exact size_slice (by omega)) (by omega) (by rw [toList_slice_zero, e3]; exact List.prefix_refl _) (by omega)
      vc
      simp only [e1, if_pos sb]
      exact good c e2 _ h_j_unpackw.1 h_j_unpackw.2.1 h_j_unpackw.2.2 (by omega) bb
    · vc
      split
      · next e e1 =>
        rw [if_neg fun sb => hc (hcut.trans (bit_pos ⟨sb, Classical.byContradiction fun z => by rw [ta_none z] at e1; cases e1⟩))]
        exact bad
      · exact bad
theorem locked_spec (T : Tied O o) (hg : k = D.chalIx ∧ k ≤ 8) :
    r_locked.Does O [k] [a, hd, b] fun _ out => Sat s (s.at i) (answer o s D h (s.at i) 6 b.toList) (out 0) := by
  have nn : b.toList ≠ [] := fun e => ne (size_of_toList e)
  have sa := g.data.size
  have ba := g.bnd
  have sh := H.size
  have n3 := g.flags.nums.2.2.2.1
  have z5 := H.sizes.2.2.2.2.2 h.lk k g.ok.lk hg.2
  have bad := g.name H
  have L := lockat_spec O H g.ok.lk hg.2
  have sl := g.data.m3.slab (c := s.encRespAt h.lk k) (e := 64) (by omega) (by omega)
  have C := fun sb => content_spec O H T (D := D) (x := b) g ⟨sb, bb⟩ hg
  unfold answer
  simp only [nn, if_false, Nat.reduceEqDiff, length_toList', ← hg.1, ← sl]
  generalize h.name = Y at bad ⊢
  generalize s.encRespAt h.lk k = p at *
  vc_start
  vc_call Does.args O L _ _ (by rw [n3]) rfl
  subst h_r_lockat
  vc_step 2
  rw [← hy]
  vc_cut ok = bit (b.size = 5440 ∧ b.toList.take 64 = (slice h y 64).toList)
  · vc_split
    · vc
      rw [h_same, ← toList_slice_zero]
      exact bit_congr ⟨fun z => ⟨hc, by rw [z]⟩, fun z => Array.toList_inj.1 z.2⟩
    · vc
      exact (bit_neg fun z => hc z.1).symm
  · vc_split
    · have z := bit_eq_one.1 (hcut ▸ hc)
      have sb := z.1
      vc_step 1
      vc_call C sb
      vc
      rw [if_pos z]; exact h_r_content
    · vc
      rw [if_neg fun z => hc (hcut.trans (bit_pos z))]; exact bad
end Threshold.RPf
