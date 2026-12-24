import CoordinatorProg.LineKeys
import CoordinatorProg.LineStep
/-! The entry l_tell. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {op : Ops} {lot : Lot} {B : Ledger}

theorem tell_first (f : Fine lot) (v : View) (i : Place) : (lot.R.send v zeroKey i []).seeds = [] := by
  rw [Par.send, if_neg (by rw [show lot.R.kind = .batch from f.ok.2.1.1]; decide), if_pos f.ok.2.1, Par.sendP]
  rfl
theorem tell_plain (m : Msg) : plain ({ m with seeds := [] }, []) [] = plain (m, []) [] := by simp only [plain, encM]
theorem tell_no (v : Nat) : (slice (wr (Lang.zeros 64) 0 v) 0 1).toList = [v] := by
  rw [toList_slice_map (by simp)]; exact congrArg (· :: []) (rd_wr_same (by simp))
theorem tell_bit (p : Prop) {_ : Decidable p} : bit p = (decide p).toNat := by by_cases a : p <;> simp [bit, a]
attribute [local irreducible] Par.send plain strip L.bindsOf JPf.bindsOf Meets in
theorem tell_some (T : Tied O op) (z : Store) (pub sec inp msg priv coins : Vec) (k : Nat) (tags : Bytes) (r : BRep lot B priv) (zp : ∀ n, rd pub n = 0)
    (zs : ∀ n, rd sec n = 0) (bi : Bnd inp 256) (em : msg.toList = k :: tags) (bms : Bnd msg 256) (bcs : Bnd coins 256) (w : Bool × Option Rerun)
    (ew : w = tell op lot B (fits lot.U lot.hd pub.size sec.size) (lot.at k) inp.toList tags coins.toList) :
    l_tell.Gives O [pub, sec, inp, msg, priv, coins] fun l => Out.Did z l [w.1.toNat] (Run op (w.2.map (lot, B, ·))) := by
  have f := r.fine
  obtain ⟨sp, bv⟩ := r.size
  obtain ⟨n1, n2, n3, -⟩ := f.nums
  have bp : Bnd pub 256 := fun n => by rw [zp]; decide
  have bs : Bnd sec 256 := fun n => by rw [zs]; decide
  have r0 := r.round.1
  obtain ⟨-, -, -, -, -, -, p7, p8, -⟩ := r.hd.1.par
  rw [rd_slice_lt (by omega)] at p7 p8
  dsimp only [Nat.reduceAdd] at p7 p8
  have sm : msg.size = tags.length + 1 := size_of_toList em
  have m0 : rd msg 0 = k := rd_of_toList em
  have nil : inp.toList = [] ↔ inp.size = 0 := by rw [← length_toList', List.length_eq_zero_iff]
  have off : ∀ (s : Vec) v, Out.Did z [.commit (pub.toList, s.toList), .reply [v] []] [v] (Run op none) := fun s _ => y_did (y_none (zp 0))
  unfold tell at ew
  dsimp only at ew
  rw [← room_eq, length_toList', length_toList' (a := coins)] at ew
  vc_start
  vc_step 2
  · vc
    rw [ew, if_pos fun x => by have := (y_at f).1 x.2.2.1; have := mt nil.2 x.2.2.2; omega]
    exact off _ _
  have lt : k < lot.R.places.length := by omega
  have me := (y_at f).2 lt
  have gl := fc_others f.sorted me
  vc_step 1
  have S := head_spec O r lt (size_zeros (n := 608))
  vc_call S
  obtain ⟨⟨a1, -, a2, a3, -⟩, -⟩ := h_l_head
  generalize lot.at k = i at *
  vc_call (room_spec O lot.U lot.hd i _ _ _ a1 f.ok.1)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h_j_room
  replace b1 : Params lot.R i hd := b1
  replace a2 := a2.keep (b := hd) (b1.size.trans a1.size.symm) fun x _ _ => b5 x (by omega)
  replace a3 := a3.keep (b := hd) (b1.size.trans a1.size.symm) fun x _ _ => b5 x (by omega)
  have bh := b1.bnd
  vc_step 1
  · vc
    rw [ew, if_pos fun x => by rw [bit_pos x.1] at b6; omega]
    exact off _ _
  have rm : room eng lot.U lot.hd pub.size sec.size := Classical.byContradiction fun x => hc (b6.trans (bit_neg x))
  rw [if_neg (not_not_intro ⟨rm, by omega, me, mt nil.1 (by omega)⟩)] at ew
  obtain ⟨q1, q2, q3, q4⟩ := rm
  have H : Hdr lot.R i (eng.ep lot.R) (eng.es lot.R) (eng.mx lot.R) hd (pxOf pub) (sxOf sec) :=
    ⟨b1, f.ok.1, ⟨b2, by rw [size_pxOf (by omega)]; unfold Lot.R; omega⟩, ⟨b3, b4, by rw [size_sxOf (by omega)]; unfold Lot.R; omega⟩, bp.slice, bs.slice⟩
  vc_step 2
  vc_call (j_nseeds.spec O _ b1 f.ok.1)
  obtain rfl : c = lot.seedNo i := h_j_nseeds.1.trans (y_seeds f).1
  have c40 : lot.seedNo i ≤ 40 := by unfold Lot.seedNo; split <;> omega
  rw [show (lot.R.places.filter (· ≠ i)).length = g by omega] at ew
  vc_step 2
  · vc
    rw [ew, if_pos (by omega), tell_no]
    exact off _ _
  rw [if_neg (by omega)] at ew
  vc_step 2
  · vc
    rw [ew, if_pos (by omega)]
    exact off _ _
  rw [if_neg (by omega)] at ew
  have et : (slice msg 1 (64 * g)).toList = tags := by rw [toList_slice, em, List.drop_one, List.tail_cons, List.take_of_length_le (by omega)]
  have ed : (slice inp (128 * g) l).toList = inp.toList.drop (128 * g) := by
    rw [toList_slice, List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)]
  have sl : (slice inp (128 * g) l).size = l := size_slice (by omega)
  have el : (inp.toList.drop (128 * g)).length = l := by rw [← ed, length_toList', sl]
  vc_step 1
  vc_call (xor_spec O size_zeros ⟨size_slice (by omega), bms.slice⟩ (by omega))
  obtain ⟨x1, x2, x3⟩ := h_l_xor
  vc_step 1
  have C := j_cover.spec O T B.rid i (some true) (inp.toList.drop (128 * g)) (splice (Lang.zeros 10752) 0 (slice inp (128 * g) l)) x (slice hd 480 64) 0
    ⟨x2, x3⟩ (Keyed.y64 a3) ⟨ed ▸ Has.splice (by rw [size_zeros]; omega), by omega⟩ ((Bnd.zeros (by decide)).splice bi.slice) (by rw [size_splice, size_zeros]; decide)
  rw [← b1.par.2.1, show wtByte (some true) = 1 from rfl, x1, et, show xorB _ _ = strip op (tagSum g tags) B.rid i true (inp.toList.drop (128 * g)) by rw [strip], el] at C
  vc_call C
  obtain ⟨-, bt, c3, -⟩ := h_j_cover
  have ls := (y_strip (o := op) (i := i) (tagSum g tags) B.rid true _).trans el
  generalize strip op (tagSum g tags) B.rid i true (inp.toList.drop (128 * g)) = tx at *
  have st : t.size = 10752 := by simpa using sz_t
  have ct : ∀ a b, a + b ≤ l → (slice t a b).toList = cut tx a b := fun a b q => by rw [← c3.2, fc_cut _ (by omega), Nat.zero_add, toList_slice]; rfl
  have e48 : slice t 0 64 = Lang.zeros 64 ↔ tx.take 64 = Out.zeros 64 := by rw [← Array.toList_inj, ct _ _ (by omega), toList_zeros]; rfl
  clear C S
  vc_step 2
  · have gg : g = lot.R.places.length - 1 := by omega
    vc_call (meets_spec O T (a := inp.toList) f b1 (Keyed.y64 a3) ⟨gg ▸ size_slice (by omega), bms.slice⟩ ⟨gg ▸ size_slice (by omega), bi.slice⟩ (gg ▸ toList_slice))
    have := h_l_meets ▸ bit_le
    vc
    rw [ew, if_pos fun x => by rw [bit_pos (e48.2 x)] at h_same; omega, tell_no, h_l_meets, et, tell_bit]
    exact off _ _
  rw [if_neg (not_not_intro (e48.1 (Classical.byContradiction fun x => hc (h_same.trans (bit_neg x)))))] at ew
  vc_step 1
  vc_call (keys_spec O f b1 rfl (by omega) ⟨by rw [size_slice (by omega)]; omega, bt.slice⟩)
  obtain ⟨k1, k2, k3, k4⟩ := h_l_keys
  rw [ct _ _ (by omega)] at k2 k4
  obtain ⟨Y, hY⟩ : ∃ Y : Rerun, ⟨i, tab (lot.seedNo i) fun s => cut tx (64 + 64 * s) 64,
    (lot.R.places.filter (· ≠ i)).zipIdx.map fun j => (j.1, cut tx (64 + 64 * (lot.seedNo i + j.2)) 64), zeroOm, []⟩ = Y := ⟨_, rfl⟩
  replace ew : w = if coins.toList ≠ L.bindsOf op lot B i Y.seeds Y.rk then (true, none) else (false, some Y) := by subst hY; exact ew
  obtain ⟨y1, y2, y3⟩ := keys_open (op := op) (t := tx) f ⟨sz_ks, k1⟩ a3 (fun s q => by rw [k2 s q, fc_cut _ (by omega)]) k3
    (fun u j q => by have := (List.getElem?_eq_some_iff.1 q).1; rw [k4 u j q, fc_cut _ (by omega)]) Y hY.symm
  have yi : Y.i = i := by rw [← hY]
  have yt : Y.tr = [] := by rw [← hY]
  have yo : Y.ω = zeroOm := by rw [← hY]
  rw [y3] at ew
  clear hY y3 k2 k4
  have e2 := H.eng
  have D := bound_spec O T (a := coins) f b1 ⟨sz_ks, k1⟩ a3 a2 H.bsx (by omega) ⟨by omega, bcs⟩
  generalize (JPf.bindsOf op lot.R i B.rid (lot.nonce B i) ks).flatten = bl at *
  rw [size_sxOf (by omega)] at e2
  dsimp only [sxOf] at D
  vc_call D
  obtain ⟨d4, d6, d7⟩ := h_l_bound
  clear D
  have s2 := sz_sec'
  generalize sec' = u at *
  vc_step 1
  · vc
    rw [ew, if_pos fun x => by rw [bit_pos x] at d7; omega, tell_no]
    exact off _ _
  rw [if_neg (not_not_intro (Classical.byContradiction fun x => hc (d7.trans (bit_neg x))))] at ew
  have N := eng.first_spec O op T lot.R i B.rid (Y.view op lot B) zeroKey lot.x.key (pxOf pub) u (Lang.zeros 4) hd ks trivial
    (H.keep ⟨b1.size, bh⟩ (fun _ _ _ _ _ _ => rfl) ⟨rfl, H.bpx⟩ ⟨by rw [size_sxOf (by omega)]; omega, d4⟩) y2 size_zeros (by rw [rd_zeros]; omega)
    (fun n _ => by rw [rd_pxOf, zp]) fun n q => by rw [d6 n q, rd_slice_lt (by omega), zs]
  have tx' := step_text (op := op) (B := B) (Y := Y) (ks := ks) f (by rw [yi]; exact y1)
  dsimp only [pxOf] at N tx'
  rw [yi, yt, if_pos (tell_first f _ _), tell_plain] at tx'
  vc_step 1
  vc_call N
  obtain ⟨v1, v2, w1, -, ⟨-, w2, -⟩, w3⟩ := h_j_efirst
  rw [← tx'] at w1 w2 w3
  rw [rd_zeros, Nat.add_zero] at w1
  rw [← yt] at v2
  subst yi
  have mx := y_mx f
  have s1 := sz_pub'
  have s3 := sz_sec'
  generalize pub' = px at *
  generalize sec' = sx at *
  clear N tx'
  vc_step 4
  vc_call (j_put64.spec O _ _ (size_slice (by first | omega | (simp only [size_splice]; omega))) (by omega))
  vc
  rw [ew]
  have t1 : (slice priv 6144 32).size = 32 := size_slice (by omega)
  have t2 : (slice priv 24576 1408).size = 1408 := size_slice (by omega)
  have sh := b1.size
  refine y_run (r := [0]) (y_make f (px := px) (sx := sx) (hd := hd) (ks := ks)
    ((((((bp.splice v1.bpx).splice bv.slice).splice bh).splice bv.slice).splice (y_le h_j_put64)).wr (by omega)) (((bs.splice d4).splice v1.bsx).splice k1)
    (by simp only [size_wr, size_splice]; omega) (by simp only [size_splice]; omega) (fun n q => ?_) (fun n q => ?_) (fun n q => ?_) (fun n q _ => ?_) v1 y2 v2
    ⟨by rw [rd_wr_same (by simp only [size_splice]; omega), yt]; rfl, by rw [yt]; decide⟩ ?_ (fun n q => ?_) (by rw [yo]; exact ⟨rfl, rfl⟩) y1 w1 ?_ w3)
  · rw [rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega),
      rd_splice_in (by omega) (by omega) (by omega), Nat.add_sub_cancel_left]
  · rw [rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by rw [size_splice]; omega), Nat.add_sub_cancel_left]
  · rw [rd_splice_in (by omega) (by omega) (by simp only [size_splice]; omega), Nat.sub_zero]
  · rw [rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by simp only [size_splice]; omega),
      Nat.add_sub_cancel_left]
  · have q := r.key
    have l32 : (rhoBytes lot.x.key.ρ).length = 32 := by simp [rhoBytes, tab]
    rw [keyBytes, Key.pk_eq, List.append_assoc, List.append_assoc] at q
    refine (has_append.1 q).1.move (by simp only [size_wr, size_splice]; omega) fun n q => ?_
    rw [rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega),
      rd_splice_in (by omega) (by omega) (by simp only [size_splice]; omega), Nat.add_sub_cancel_left, rd_slice_lt (by omega)]
  · have l64 := len_y (B.ths n)
    refine (r.ths n q).move (by simp only [size_wr, size_splice]; omega) fun a b => ?_
    rw [rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by simp only [size_splice]; omega), rd_slice_lt (by omega),
      show 24576 + (1024 + 64 * n + a - 1024) = 24576 + 64 * n + a by omega]
  · rw [← w2, ← h_j_put64]
    exact (Has.splice (by simp only [size_splice]; omega)).keep size_wr fun k a _ => rd_wr_ne (by omega)
theorem line_tell : ∀ O o, Tied O o → ∀ x p a b r k t h, Rep o x p → IsBytes r → k < 256 → IsBytes t → IsBytes h →
    let z : Store := (.replicate a 0, .replicate b 0); let v := x.map fun x => (x, tell o x.1 x.2 (fits x.1.U x.1.hd a b) (x.1.at k) r t h)
    Out.Did z (marks O l_tell [z.1, z.2, r, k :: t, p, h]) [(v.elim false (·.2.1)).toNat] (Run o (v.bind fun v => v.2.2.map (v.1.1, v.1.2, ·))) := by
  intro O o T x p a b r k t h g br hk bt bh
  have z : ∀ a n, rd (List.replicate a 0).toArray n = 0 := fun a n => (rd_of_toList rfl).trans (keys_zero a n)
  have bm : Bnd (k :: t).toArray 256 := Bnd.toArray (by decide) (List.forall_mem_cons.2 ⟨hk, bt⟩)
  refine y_marks rfl ?_
  cases x with
  | none =>
    have p0 := y_zero (o := o) (z := (p, [])) g.2.2
    have sp : p.toArray.size = 2 ^ 18 := g.1
    have bp := Bnd.toArray (L := 256) (by decide) g.2.1
    have sm : (k :: t).toArray.size = t.length + 1 := rfl
    dsimp only at p0
    vc_start
    vc_step 2
    · vc; exact y_did (y_none (z a 0))
    · omega
  | some x => exact tell_some O T _ _ _ r.toArray _ p.toArray h.toArray k t g (z a) (z b) (Bnd.toArray (by decide) br) rfl bm (Bnd.toArray (by decide) bh) _ (by simp)
end Threshold.JPf.Ln
