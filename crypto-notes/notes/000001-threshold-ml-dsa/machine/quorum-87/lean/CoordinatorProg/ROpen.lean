import CoordinatorProg.RSheet
import CoordinatorProg.RPick
import MoulinProg.OStart
/-! The entry open. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
theorem op_ph {x r : Nat} (a : 1024 ≤ x) (b : x < 1048) (e : x % 256 = r) : r = x - 1024 := by omega
theorem Parts.ph (p : Parts s a b) (ba : Bnd a 256) : rd a (32 + 2 * s.n) = phNo s.I := by
  have n := p.n
  obtain ⟨-, e, g, c⟩ := p.I
  rw [codes_eq, size_slice (by omega), show (2 * s.n + 2) / 2 = s.n + 1 by omega] at e
  have g := g.2.2.2.1
  rw [← e, codes_facts.1] at g
  rw [← e, codes_facts.2.2, sh_lt] at c
  rw [← rd_slice_lt (n := 2 * s.n + 2) (by omega), op_ph g c (cod_lt ba.slice _).2.2, ← codes_facts.2.2, e]
theorem op_nil : encC .nil ++ encAux (Common.nil).aux = List.replicate 12 0 := by
  have : encE (fun _ => E2E.Vec.nil) = [0, 0] := by
    have f : ids.filter (fun j => (E2E.Vec.nil).p ≠ [] ∨ (E2E.Vec.nil).q ≠ []) = [] := List.filter_eq_nil_iff.2 fun _ _ => by simp [E2E.Vec.nil]
    unfold encE; dsimp only; rw [f]; rfl
  unfold encC; rw [show (Common.nil).ents = fun _ => E2E.Vec.nil from rfl, this]; rfl
theorem head_spec (T : Tied O o) {v z : Vec} (R : Reads s v.toList m.toList z.toList x.toList) (bv : Bnd v 256) (bm : Bnd m 256) (bz : Bnd z 256)
    (z0 : hd = Lang.zeros 512) (e : k = s.n) : r_head.Does O [k] [hd, v, m, z] fun _ out => Hd o s (out 0) := by
  have p := parts_of R bz
  have p1 := p.n
  have p2 := p.head
  have t1 := bz 2600
  have t2 := bz 2603
  have sh : hd.size = 512 := z0 ▸ size_zeros
  have bh : Bnd hd 256 := z0 ▸ Bnd.zeros (by decide)
  subst e
  clear z0
  vc_start
  vc
  rotate_left
  · split <;> omega
  have en : (if a < b then b else a) = s.need := by split <;> split at ha <;> omega
  obtain rfl : w = s.S.length := by omega
  subst hy
  have eM := R.req.2.2.2.2.1
  have l32 : s.ms.length = 32 := R.req.1
  have em : hd'_0.toList = bytesOf (s.mu o) := by rw [xof_hd'_0, xof_t_0, p.pk, eM]; exact mu_eq O T _ _ (keyBytes_bytes s.k).2.2 (eM ▸ R.req.2.2.2.2.2)
  have e1 : t.toList = bytesOf (s.th1 o) := by
    have c : (slice (wr (wr (Lang.zeros 16) 0 67) 3 (s.n + 1)) 3 1).toList = [s.I.length] := by
      rw [toList_slice_map (by simp), p1.2.2.1]; simp [rd_wr]
    rw [xof_t, p.ys.2, c, p.I.1, p.ms, eM, show (slice (wr (Lang.zeros 16) 0 67) 0 3).toList = [67, 0, 0] by decide +kernel, Sheet.th1, pubH,
      ← Tied.y T (c := .pub (.sign s.th s.I (s.ms ++ s.M))) ⟨by omega, sh_small p.I.2.2.1, fun y hy =>
        (List.mem_append.1 hy).elim (fun g => bv.slice.mem (p.ms ▸ g)) fun g => bm.mem (eM ▸ g)⟩ rfl]
    simp [input, encPub, show Moulin.le 2 0 = [0, 0] from rfl]
  have e2 : hd'.toList = bytesOf (th2 o s) := by
    have c : (slice (wr (wr (wr (Lang.zeros 16) 0 67) 3 (s.n + 1)) 0 66) 0 3).toList = [66, 0, 0] := by
      rw [toList_slice_map (by simp)]; simp [rd_wr, List.range_succ]
    have v0 : VecOk .nil := ⟨by decide, by decide⟩
    rw [xof_hd', c, toList_zeros, e1, th2, pubH, ← Tied.y T (c := .pub (.view (s.th1 o) .nil)) ⟨v0, fun _ => v0, trivial, by decide⟩ rfl]
    simp only [input, encPub, List.append_assoc, op_nil]; rfl
  have ph := p.ph bv
  have p24 := p.I.2.2.2
  rw [en, ph]
  generalize hc : wr (wr (wr (wr (wr (wr (wr hd 0 1) 1 (rd z 2600)) 2 f) 3 s.need) 4 s.S.length) 5 s.n) 6 (phNo s.I) = c
  have sc : c.size = 512 := by rw [← hc]; simpa using sh
  have bc : Bnd c 256 := hc ▸ ((((((bh.wr (by decide)).wr t1).wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega)
  refine ⟨by simpa using sc, ((((((bc.splice bv.slice).splice bv.slice).splice bz.slice).splice bz.slice).splice bnd_hd'_0).splice bnd_t).splice bnd_hd',
    ?_, ⟨Has.of_slice' (n := 2 * s.n + 2) (by simp only [size_splice]; omega) ?_, p.I.2.2⟩, ⟨l32, Has.of_slice' (n := 32) (by simp only [size_splice]; omega) ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, fun u hu => ?_, by omega, p.S.2.1, fun i hi => by have := p.S.2.2 i hi; omega⟩
  · simp (disch := omega) only [rd_splice_out]
    simp [← hc, rd_wr, sh]; omega
  all_goals simp (disch := first | omega | (simp only [size_splice]; omega)) only [slice_splice_out, slice_splice_same, rd_splice_out, rd_splice_add]
  · exact p.I.1
  · exact p.ms
  · exact p.ys.1
  · exact e1
  · exact e2
  · exact em
  · rw [rd_of_toList p.S.1, Sheet.at, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu]; rfl
theorem op_partySlot (H : Hd o s hd) {v : Place} (sa : a.size = 262144) (e : ∀ n, rd a n = if n = 0 then 1 else 0) : Sat s v { opn := 1 } a := by
  have z : ∀ n, 1 ≤ n → rd a n = 0 := fun n c => by rw [e, if_neg (by omega)]
  have mk : ∀ y, 1 ≤ y → Mk s a y (fun _ => false = true) := fun y c u _ => (z _ (by omega)).trans (bit_not nofun)
  have pd : ∀ y n, 1 ≤ y → Pad a y n [] := fun y n c t _ => z _ (by omega)
  obtain ⟨-, p1, -, p2, -⟩ := H.sizes
  refine ⟨fun n => by rw [e]; split <;> decide, ⟨by simp [e], by simp [e], by simp [e], fun k _ => z _ (by omega)⟩, ⟨sa, mk _ (by omega),
    fun _ _ => mk _ (by omega), fun _ _ => mk _ (by omega), pd _ _ (by omega), fun c hc => ?_, fun k hk => ?_, fun _ _ => pd _ _ (by omega),
    fun _ _ _ _ => pd _ _ (by omega), pd _ _ (by omega), Wd.zeros (fun n c _ => z n (by omega)) (by omega), pd _ _ (by omega)⟩,
    ⟨by decide, by decide, ⟨nofun, fun _ => rfl⟩, rfl, nofun, nofun, ⟨by decide, nofun⟩, nofun, nofun⟩⟩
  · obtain rfl : c = 0 := Nat.le_zero.1 hc
    exact Wd.zeros (fun n c _ => z n (by omega)) (by omega)
  · have := p2 k
    exact Wd.zeros (fun n c _ => z n (by unfold entAt at c; split at c <;> omega)) (by unfold entAt cap; split <;> omega)
theorem op_yp {g : Nat → Nat → Fq} (e : x.toList = encQ (tab 5376 fun t => g (t / 1792) (t % 1792))) (hj : j < 3) :
    (slice x (5376 * j) 5376).toList = encQ (tab 1792 (g j)) := by
  have sx : x.size = 16128 := by rw [size_of_toList e, JPf.length_encQ, length_tab]
  have q : ∀ (n : Nat) (f : Nat → Fq), encQ (tab n f) = (List.range n).flatMap fun t => le 3 (f t).val := fun n f => by rw [encQ, tab, List.flatMap_map]
  have w := sh_whole e
  rw [q, sh_rows (fun _ => JPf.length_le 3 _) (Nat.zero_le _)] at w
  have r : Has x (5376 * j) (encQ (tab 1792 (g j))) := by
    rw [q, sh_rows (fun _ => JPf.length_le 3 _) (by omega)]
    intro t ht
    have := w (1792 * j + t) (by omega)
    rwa [show (1792 * j + t) / 1792 = j by omega, show (1792 * j + t) % 1792 = t by omega, show 0 + 3 * (1792 * j + t) = 5376 * j + 3 * t by omega] at this
  simpa only [JPf.length_encQ, length_tab] using r.slice
theorem op_whole (F : Fix o s pub) (g : rd pub 512 = 8) (z : ∀ n, 512 < n ∧ n < 8192 ∨ 65536 ≤ n → rd pub n = 0) (ss : sec.size = 33554432)
    (e : ∀ n, rd sec n = if n % 262144 = 0 ∧ n / 262144 < s.S.length then 1 else 0) : Whole o s {} pub sec := by
  have sp := F.size
  have ok := F.hd.ok
  have zs : ∀ y n t, 512 < y ∧ y + n ≤ 8192 ∨ 65536 ≤ y → rd (slice pub y n) t = 0 := fun y n t c => by
    rw [rd_slice]; split
    · exact z _ (by omega)
    · rfl
  have bs : ∀ y n, 512 < y ∧ y + n ≤ 8192 ∨ 65536 ≤ y → Bnd (slice pub y n) 256 := fun y n c t => by rw [zs y n t c]; decide
  have st : ∀ t, rd (slice pub 512 16) t = if t = 0 then 8 else 0 := fun t => by
    rw [rd_slice]; split <;> split
    · next c => rw [c]; exact g
    · exact z _ (by omega)
    · omega
    · rfl
  refine ⟨F, ⟨size_slice (by omega), fun t => by rw [st]; split <;> decide, by simp [st, bit], ⟨by decide, fun c => absurd c (by decide)⟩,
      fun k _ => by rw [st, if_neg (by omega)]; rfl, fun _ _ => rfl⟩,
    ⟨size_slice (by omega), bs _ _ (by omega), by decide, fun g hg => pk_zero (by rw [size_slice (by omega)]; omega) fun _ _ => zs _ _ _ (by omega)⟩,
    ⟨size_slice (by omega), bs _ _ (by omega), fun c => absurd rfl c⟩, ⟨size_slice (by omega), fun c => absurd rfl c⟩,
    ⟨size_slice (by omega), bs _ _ (by omega), fun k hk => ⟨nofun, fun u hu => Wd.zeros (fun _ _ _ => zs _ _ _ (by omega)) ?_⟩⟩,
    ss, fun n => by rw [e]; split <;> decide, fun u hu => op_partySlot F.hd (size_slice (by omega)) fun n => ?_⟩
  · have p := F.hd.sizes.2.2.2.1 k
    have := Nat.mul_le_mul (show 8 * s.len k ≤ 80 by omega) (show u ≤ 128 by omega)
    rw [size_slice (by omega)]; omega
  · rw [partySlotOf, rd_slice, e]
    split <;> split <;> (try split) <;> omega
theorem open_gives (T : Tied O o) (ba : Bnd a 256) (bm : Bnd m 256) (bb : Bnd b 256) (bx : Bnd x 256) (hp : pub.size = 1048576 ∧ ∀ n, rd pub n = 0)
    (hs : sec.size = 33554432 ∧ ∀ n, rd sec n = 0) {y : Option Sheet}
    (R : match y with | some s => Reads s a.toList m.toList b.toList x.toList | none => ¬ ∃ s, Reads s a.toList m.toList b.toList x.toList) :
    r_open.Gives O [pub, sec, a, m, b, x] (Ran [] (Keep o (y.map (·, {})))) := by
  obtain ⟨sp, zp⟩ := hp
  obtain ⟨ss, zs⟩ := hs
  by_cases mz : m.size = 0
  · cases y with
    | some s => exact absurd (List.eq_nil_of_length_eq_zero (length_toList'.trans mz)) (Reads.req R).2.2.2.2.2
    | none =>
      vc_start
      vc_call sheet_spec O [0] nofun ba bb bx
      vc_split
      · omega
      · vc
        exact ⟨pub, sec, rfl, sp, zp 0⟩
  vc_start
  vc_call sheet_spec O m.toList (fun g => mz (by rw [← length_toList', g]; rfl)) ba bb bx
  cases y with
  | none =>
    have e := h_r_sheet.2 R
    vc_split
    · omega
    · vc
      exact ⟨pub, sec, rfl, sp, zp 0⟩
  | some s =>
    have e := h_r_sheet.1 s R
    have p := parts_of R bb
    have p1 := p.n
    have sx : x.size = 16128 := by rw [size_of_toList R.yp, JPf.length_encQ, length_tab]
    vc_split
    rotate_left
    · omega
    vc_call head_spec O T R ba bm bb (slice_eq (by omega) size_zeros fun _ _ => by rw [zp, rd_zeros]) e
    vc
    subst e
    generalize hq : splice (splice (splice (wr (splice pub 0 pub'_0) 512 8) 8192 _) 12288 _) 40960 x = q
    have F : Fix o s q := by
      subst hq
      refine ⟨by simpa using sp, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rwa [slice_splice_out (by omega), slice_splice_out (by omega), slice_splice_out (by omega), slice_wr_out (by omega),
          slice_splice_same sz_pub'_0 (by omega)]
      · rw [slice_splice_out (by omega), slice_splice_out (by omega), slice_splice_same sz_pub'_1 (by simp only [size_wr, size_splice]; omega), p.pk]
      · rw [slice_splice_out (by omega), slice_splice_in (by omega) (by omega) (by simp only [size_wr, size_splice]; omega), slice_slice (by omega),
          show 2732 + (12288 + 8192 * j - 12288) = 2732 + 8192 * j by omega]
        exact ⟨bb.slice, by simpa only [Nat.sub_self] using (p.w j hj).slice (l := 8192) (Nat.le_refl _) (by omega) (by omega)⟩
      · rw [slice_splice_in (by omega) (by omega) (by simp only [size_wr, size_splice]; omega), Nat.add_sub_cancel_left]
        exact op_yp R.yp hj
    have g : rd q 512 = 8 := by
      rw [← hq, rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_same (by rw [size_splice]; omega)]
    have z : ∀ n, 512 < n ∧ n < 8192 ∨ 65536 ≤ n → rd q n = 0 := fun n c => by
      rw [← hq, rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_ne (by omega), rd_splice_out (by omega), zp]
    have w : rd q 4 = s.S.length := (F.rd (by decide)).trans F.hd.nums.2.2.2.2.1
    have ok := F.hd.ok
    have sq := F.size
    clear hq h_r_sheet
    vc_for ∀ n, rd sec n = if n % 262144 = 0 ∧ n / 262144 < i then 1 else 0
    · intro n; rw [zs, if_neg (by omega)]
    · vc
      intro n
      rw [rd_wr, inv]
      split <;> split <;> (try split) <;> omega
    · vc
      exact ⟨q, sec, rfl, op_whole F g z (by omega) (w ▸ inv)⟩
end Threshold.RPf
