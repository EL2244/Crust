import CoordinatorProg.REcho
import MoulinProg.STag
import MoulinProg.SSealA
import MoulinProg.OTests1
/-! The entry claim. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
/-- The buffer holds t, then zeros. -/
def Pre (a : Vec) (t : Bytes) (n : Nat) : Prop := Blank a n ∧ Has a 0 t ∧ n = t.length
section
variable {t c : Bytes} {n y : Nat}
theorem Pre.start : Pre (Lang.zeros 12288) [] 0 := ⟨⟨size_zeros, Bnd.zeros (by decide), fun _ _ => rd_zeros⟩, ⟨Nat.zero_le _, rfl⟩, rfl⟩
theorem Pre.wr (p : Pre a t n) (hy : y < 256) (hn : n < 12288) : Pre (wr a n y) (t ++ [y]) (n + 1) :=
  ⟨⟨size_wr.trans p.1.1, p.1.2.1.wr hy, fun z _ => (rd_wr_ne (by omega)).trans (p.1.2.2 z (by omega))⟩,
    has_append.2 ⟨p.2.1.keep size_wr fun z _ _ => rd_wr_ne (by have := p.2.2; omega), has_iff.2 ⟨by have := p.1.1; have := p.2.2; simp; omega, fun z hz => by
      obtain rfl : z = 0 := by simpa using hz
      rw [Nat.zero_add, Nat.add_zero, ← p.2.2, rd_wr_same (by have := p.1.1; omega)]; rfl⟩⟩, by rw [List.length_append, ← p.2.2]; rfl⟩
theorem Pre.skip (p : Pre a t n) (hn : n < 12288) : Pre a (t ++ [0]) (n + 1) := by
  have r := p.wr (y := 0) (by decide) hn
  rwa [show Lang.wr a n 0 = a from (congrArg _ (p.1.2.2 n (Nat.le_refl _)).symm).trans wr_rd] at r
theorem Pre.splice (p : Pre a t n) (e : b.toList = c) (bb : Bnd b 256) (sb : b.size = y) (hn : n + y ≤ 12288) : Pre (splice a n b) (t ++ c) (n + y) :=
  ⟨⟨size_splice.trans p.1.1, p.1.2.1.splice bb, fun z _ => (rd_splice_out (by omega)).trans (p.1.2.2 z (by omega))⟩,
    p.2.1.snoc e (by have := p.2.2; omega) (by have := p.1.1; omega), by rw [List.length_append, ← p.2.2, ← e, length_toList', sb]⟩
theorem Pre.put (p : Pre a t n) (r : Put a b n c y) : Pre b (t ++ c) y :=
  ⟨⟨r.size.trans p.1.1, r.bnd, r.zero⟩, has_append.2 ⟨p.2.1.keep r.size fun z _ _ => r.keep z (by have := p.2.2; omega),
    by rw [Nat.zero_add, ← p.2.2]; exact r.has.1⟩, by rw [List.length_append, ← p.2.2]; exact r.has.2⟩
theorem Pre.done (p : Pre a t n) (e : t = c) : n ≤ 12288 ∧ (slice a 0 n).toList = c :=
  ⟨by have := p.2.1.1; have := p.1.1; have := p.2.2; omega, by rw [p.2.2, ← e]; exact p.2.1.slice⟩
theorem cl_five (ba : Bnd a 256) (hs : y + 8 ≤ a.size) {v : FP} (e : Num.le (slice a y 8).toList 0 8 = v.val) : (slice a y 5).toList = encP [v] := by
  have r := le_num (b := (slice a y 8).toList) (fun _ hx => ba.slice.mem hx) (n := 8) (by rw [length_toList', size_slice hs])
  rw [e, show le 8 v.val = le (5 + 3) v.val from rfl, le_add] at r
  have z := congrArg (List.take 5) r
  rw [List.take_left' (length_le ..), List.take_take, ← toList_slice_zero, slice_slice (by decide)] at z
  exact z.symm
theorem cl_picks (P : Picks D pc) : (slice pc 0 (256 * D.picks.length)).toList = D.picks.flatMap encChal := by
  obtain ⟨p1, -, p2, p3⟩ := P
  have r := has_chals (a := pc) D.picks 0 (Nat.zero_le _) fun j hj => Has.of_slice (n := 256) (by
    rw [Nat.zero_add, (p3 j (by omega)).1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl) (by omega)
  have := r.slice
  rwa [length_chals] at this
theorem cl_ok (H : Hd o s hd) : ComOk (common s D k) := by
  have := (H.sizes.2.2.2.1 k).2.1
  refine ⟨⟨(by decide : 0 < 2 ^ 32), (by decide : 0 < 2 ^ 32)⟩, fun j => ?_, trivial, Nat.zero_le _⟩
  unfold common
  dsimp only
  split
  · exact ⟨by rw [length_tab]; omega, (by decide : 0 < 2 ^ 32)⟩
  · exact ⟨by decide, by decide⟩
end
theorem input_thash (key : Bytes) (y : Y) (a b : Place) :
    input (.key key (.thash y a b)) 0 = 83 :: 0 :: 0 :: (key ++ (bytesOf y ++ [a.val, b.val])) := by
  simp [input, encKeyed, Seal.le2]
theorem plead_spec (T : Tied O o) (H : Hd o s hd) (S : PartySlots s D sec) (L : Lists s D cb) (P : Picks D pc) (hi : i < s.S.length) (hu : u < s.S.length)
    (ne : u ≠ i) (hk : k < 6) (sd : (D.partySlot (s.at i)).said k (s.at u) = true ∧ (k = 0 ∨ D.picks ≠ []))
    (e : l = D.picks.length) (z : out = Lang.zeros 12288) :
    r_plead.Does O [i, u, k, l] [out, sec, cb, hd, pc] fun r z => r ≤ 12288 ∧ (slice (z 0) 0 r).toList = claim o s D (s.at i) (s.at u) k := by
  have shd := H.size
  have bh := H.bnd
  have w := H.ok
  have sc := L.1
  have bc := L.2.1
  have sp := P.1
  have bp := P.2.1
  have l6 := P.2.2.1
  obtain ⟨ss, bs, G⟩ := S
  have gu := (G u hu).data
  have su := gu.size
  obtain ⟨y1, y2, y3, -⟩ := H.ys
  obtain ⟨z1, z2, -⟩ := H.sizes
  have p0 : Pre out [] 0 := z ▸ Pre.start
  have so := p0.1.1
  have bo := p0.1.2.1
  have n6 := H.nums.2.2.2.2.2.2
  have c24 := H.codes.2.2
  have pu := H.place u hu
  have pi := H.place i hi
  have K := slot_spec O H hi hu ne.symm
  have V := fun {out y} B => vec_spec O H (out := out) (y := y) B L (k := k - 1) (by omega) hu
  have C := common_spec O H Pre.start.1 L (k := 0) (by decide) (by decide)
  have pk := cl_picks P
  have ck := cl_ok (D := D) (k := 0) H
  have h64 : ∀ y, y ≤ 256 → (slice hd y 64).size = 64 := fun y _ => size_slice (by omega)
  have tg : ∀ j, j < 2 → s.slot (s.at u) (s.at i) < s.S.length - 1 →
      (slice sec (262144 * u + 94208 + 4096 * (j + 1) + 32 * s.slot (s.at u) (s.at i)) 32).toList = etag s D j (s.at u) (s.at i) := fun j hj lt => by
    rw [show 262144 * u + 94208 + 4096 * (j + 1) + 32 * s.slot (s.at u) (s.at i) = 262144 * u + (98304 + 4096 * j + 32 * s.slot (s.at u) (s.at i)) by omega,
      partySlot_slice (by omega)]
    exact (gu.tags j hj).slab (by omega) (by omega)
  have vt : s.slot (s.at u) (s.at i) < s.S.length - 1 →
      (slice sec (262144 * u + 118784 + 64 * s.slot (s.at u) (s.at i)) 64).toList = vtag s D (s.at u) (s.at i) := fun lt => by
    rw [Nat.add_assoc, partySlot_slice (by omega)]
    exact gu.m1.slab (by omega) (by omega)
  have tm : 3 ≤ k → s.slot (s.at u) (s.at i) < s.S.length - 1 → Wd 8 (slice sec (262144 * u + 4104 + 30720 * (k - 3) + 80 * s.slot (s.at u) (s.at i)) 80) 0 10
      fun e => (((D.partySlot (s.at u)).ent (2 + (k - 3))).getD []).getD (1 + 10 * s.slot (s.at u) (s.at i) + e) 0 := fun c lt => by
    have r := gu.ent (2 + (k - 3)) (by omega)
    rw [entAt, cap, if_neg (by omega), if_neg (by omega)] at r
    have r := (r.sub (k := 1 + 10 * s.slot (s.at u) (s.at i)) (m := 10) (by omega)).slice
      (u := 4104 + 30720 * (k - 3) + 80 * s.slot (s.at u) (s.at i)) (l := 80) (by omega) (by omega) (by omega)
    rw [Nat.add_assoc, Nat.add_assoc, partySlot_slice (by omega), ← Nat.add_assoc]
    rwa [Nat.sub_eq_zero_of_le (n := 4096 + _ + _) (by omega)] at r
  have tk : 3 ≤ k → (slice sec (262144 * i + 94208 + 4096 * k + 32 * u) 32).toList = slab ((D.partySlot (s.at i)).tick (k - 3) (s.at u)) 0 32 := fun c => by
    have := (G i hi).data.size
    rw [show 262144 * i + 94208 + 4096 * k + 32 * u = 262144 * i + (106496 + 4096 * (k - 3) + 32 * u + 0) by omega, partySlot_slice (by omega)]
    exact ((G i hi).data.tick (k - 3) (by omega) u hu).slab (by omega) (by omega)
  have xv : 3 ≤ k → (slice cb (10320 * (k - 1) + 8 * (u + 1)) 5).toList = encP [((common s D (k - 1)).ents (s.at u)).p.headD 0] := fun c => by
    have r := L.head H (j := k - 3) (u := u + 1) (by omega) (by omega)
    rw [show 2 + (k - 3) = k - 1 by omega, show ptAt s (u + 1) = ptP (s.at u) from if_neg (by omega)] at r
    rw [cl_five bc (by omega) r, common]
    dsimp only
    rw [if_pos (H.mem hu).1, Sheet.len, if_neg (by omega), if_neg (by omega)]
    cases val D (k - 1) (ptP (s.at u)) <;> rfl
  rw [claim, if_neg fun c => c ⟨(H.mem hi).1, (H.peer hu hi).1.2 ne, hk, sd⟩]
  clear z G gu H L P
  subst e
  rename Sheet => sh
  vc_start
  vc_call K
  obtain ⟨rfl, lt⟩ := h_r_slot
  replace tg := fun j hj => tg j hj lt
  replace vt := vt lt
  replace tm := fun c => tm c lt
  vc_step 1
  subst hy
  vc_step 1
  vc_split
  · vc
    rw [if_pos hc]
    have sv : (slice sec (262144 * u + 118784 + 64 * sh.slot (sh.at u) (sh.at i)) 64).size = 64 := size_slice (by omega)
    refine ((((p0.skip (by decide)).splice y2 bh.slice (h64 _ (by decide)) (by decide)).wr (y := 2) (by decide) (by decide)).splice
      (c := (o.ro (.key (vtag sh D (sh.at u) (sh.at i)) (.thash (sh.th1 o) (sh.at u) (sh.at i)))).take 64) ?_ bnd_out' sz_out' (by decide)).done (by simp [encTy, wtByte])
    rw [← vt, ← Tied.take T (c := .key _ (.thash (sh.th1 o) (sh.at u) (sh.at i))) (Seal.octs_of sv bs.slice) rfl (by decide), xof_out', Seal.slice3 (by simp),
      Seal.slice2 (by simp), y2]
    refine congrArg (stream O .cshake · 64) ?_
    rw [input_thash]
    simp [rd_wr, pu, pi]
  rw [if_neg hc]
  have k0 := hc
  vc_split
  · vc_step 1
    have p1 := p0.wr (y := 1) (by decide) (by decide)
    vc_split
    · subst hc
      have p2 := (p1.splice y3 bh.slice (h64 _ (by decide)) (by decide)).wr (y := 13) (by decide) (by decide)
      vc_step 3
      vc_call V p2.1 (by decide)
      have l1 := h_r_vec.2
      vc
      rw [if_pos rfl, hl]
      exact ((p2.put h_r_vec.1).splice (tg 0 (by decide)) bs.slice (size_slice (by omega)) (by omega)).done (by simp [encTy, encTn, th2])
    · obtain rfl : k = 2 := by omega
      vc_call C
      obtain ⟨c1, c2, c3⟩ := h_r_common
      have c4 := (Pre.start.put c1).done rfl
      vc_call j_view.spec O T (th2 o sh) (common sh D 0) (slice out 1 64) (slice hd 192 64) t #[] #[] 8 n 0 (size_slice (by omega)) y3
        ⟨by decide, by omega, by omega⟩ ck (by
          rw [cut, ← toList_slice, ← toList_slice_zero, List.append_nil, ← toList_slice_add (o := 0), show 8 + (n - 8) = n by omega]
          exact c4.2) rfl
      have p2 := (((p1.splice h_j_view (Pf.bnd_of_bytes h_j_view (Pf.bytesOf_lt _)) sz_out' (by decide)).wr (y := 16) (by decide) (by decide)).wr
        (y := D.picks.length) (by omega) (by decide)).splice pk bp.slice (size_slice (by omega)) (by omega)
      vc_step 4
      subst hl
      vc_call V p2.1 (by omega)
      have l1 := h_r_vec.2
      vc
      rw [if_neg (by decide), if_pos rfl, hl]
      exact ((p2.put h_r_vec.1).splice (tg 1 (by decide)) bs.slice (size_slice (by omega)) (by omega)).done (by simp [encTy, encTn, th2])
  · have k3 : 3 ≤ k := by omega
    vc_step 5
    vc_call ld_spec O Md.P (a := Lang.zeros 10) size_zeros (tm k3) bs.slice (by decide)
    vc_call pack_spec O Md.P (a := v) (s := slice out 72 45) h_j_ld (size_slice (by omega)) (by decide)
    have s45 := sz_out'
    vc
    rw [encZ_P] at h_j_pack
    rw [if_neg (by omega), if_neg (by omega)]
    exact (((((((p0.wr (y := 3) (by decide) (by decide)).splice y1 bh.slice (h64 _ (by decide)) (by decide)).wr (y := rd hd 6) (bh _) (by decide)).wr
      (y := k - 3) (by omega) (by decide)).splice (xv k3) bc.slice (size_slice (by omega)) (by decide)).splice h_j_pack
      (Pf.bnd_of_bytes h_j_pack (encZ_P _ ▸ encZ_bytes _)) s45 (by decide)).splice (tk k3) bs.slice (size_slice (by omega)) (by decide)).done
      (by simp [encTy, Out.term, n6])
theorem claim_gives (T : Tied O o) {y : Option (Sheet × PhaseCoord)} (K : Keep o y pub sec) (ha : a.toList = [i, u, k]) (hk : i < 256 ∧ u < 256 ∧ k < 256)
    (c d e : Vec) : r_claim.Gives O [pub, sec, a, c, d, e]
      (Ran (y.elim [] fun y => claim o y.1 y.2 (y.1.at i) (y.1.at u) k) fun p q => p = pub ∧ q = sec) := by
  have sa : a.size = 3 := size_of_toList ha
  have a0 : rd a 0 = i := rd_of_toList ha
  have a1 : rd a 1 = u := rd_of_toList ha
  have a2 : rd a 2 = k := rd_of_toList ha
  cases y with
  | none =>
    obtain ⟨sp, p0⟩ := K
    vc_start
    vc_step 4
    vc_split
    · omega
    · vc
      exact ⟨pub, sec, by simp [slice_zero], rfl, rfl⟩
  | some y =>
    obtain ⟨s, D⟩ := y
    have W : Whole o s D pub sec := K
    have H := W.fix.hd
    have w := H.ok
    have sp := W.fix.size
    obtain ⟨ss, bs, S⟩ := W.partySlots
    have p0 : rd pub 0 = 1 := (W.fix.rd (by decide)).trans H.nums.1
    have p4 : rd pub 4 = s.S.length := (W.fix.rd (by decide)).trans H.nums.2.2.2.2.1
    have g6 : rd pub 518 = D.picks.length := (rd_slice_lt (o := 512) (j := 6) (by decide)).symm.trans W.st.nums.2.2.2.2.2.2.1
    simp only [Option.elim_some]
    vc_start
    vc_step 4
    vc_split
    · have hi : i < s.S.length := by omega
      have hu : u < s.S.length := by omega
      have ne : u ≠ i := by omega
      have k6 : k < 6 := by omega
      have f := (S i hi).data.said k k6 u hu
      rw [← partySlot_rd (by omega), ← Nat.add_assoc, ← Nat.add_assoc] at f
      replace f : rd sec (262144 * i + 256 + 128 * k + u) = 1 ↔ (D.partySlot (s.at i)).said k (s.at u) = true := by
        rw [f]; exact @bit_eq_one _ (propDecidable _)
      have g : rd pub 518 ≠ 0 ↔ D.picks ≠ [] := by rw [g6]; exact not_congr List.length_eq_zero_iff
      vc_split
      · vc_call plead_spec O T H W.partySlots W.cb W.pc hi hu ne k6 ⟨f.1 hc.1, hc.2.imp (by omega) g.1⟩ g6 rfl
        have l1 := h_r_plead.1
        vc
        exact ⟨pub, sec, by rw [h_r_plead.2], rfl, rfl⟩
      · vc
        rw [claim, if_pos fun z : _ ∧ _ ∧ _ ∧ _ ∧ _ => hc ⟨f.2 z.2.2.2.1, z.2.2.2.2.imp (by omega) g.2⟩]
        exact ⟨pub, sec, by simp [slice_zero], rfl, rfl⟩
    · vc
      rw [claim, if_pos fun z => ?_]
      · exact ⟨pub, sec, by simp [slice_zero], rfl, rfl⟩
      have hi : i < s.S.length := Nat.lt_of_not_le fun x => H.far x z.1
      have hu : u < s.S.length := Nat.lt_of_not_le fun x => H.far x (List.mem_filter.1 z.2.1).1
      have := (H.peer hu hi).1.1 z.2.1
      have := z.2.2.1
      omega
end Threshold.RPf
