import SpongeProg.OpenA
/-! Round 1. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Threshold.Code Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.JCode hiding j_makee j_caps j_open j_keygene j_batche j_leavee j_joine j_pairs j_rekey j_firste
open Threshold.Moulin.Ora Threshold.JCode.Ora
variable [Kit] (O : Oracle)

theorem open_spec {os : Ops} (T : Tied O os) (hN : Near O) (W : Num → Moulin.Com) (U : Setup) (p : Party) (t : E2E.Head) (nm : Option Y) (seed hedge : Bytes)
    (eks : Place → Bytes) (file : Option File) (a b lo hi : Nat) (pub sec hd kt tk msg priv coins : Vec) (r : RAns K × SP)
    (hr : r = hello os U p t nm (num (coins.toList.drop 64)) (yAt coins.toList 0) (keyGen seed).1 (keyGen seed).2 hedge eks file)
    (h : Opening W U r.2 seed hedge eks file hd kt tk msg priv lo hi) (ha : pub = Lang.zeros a) (hb : sec = Lang.zeros b) (bc : Bnd coins 256) :
    j_open.Shows O [lo, hi] [pub, sec, hd, kt, tk, msg, priv, coins] fun n out ms =>
      Opened W U os (coins.size = 72 ∧ room eng U t a b ∧ ∀ j ∈ keyPlaces (U.par t) r.2.i, keyTaken (eks j) = true) r a b n
        (out 0) (out 1) (out 2) ms := by
  have ok := h.adm.ok
  have so := h.adm.sorted
  have e1 : r.2.hd = t := by rw [hr]; rfl
  have e2 : r.2.p = p := by rw [hr]; rfl
  have P0 := h.params
  have M := h.msg_ok
  rw [e1] at ok so P0 M
  have hs := P0.size
  have bh := P0.bnd
  have hl := places_le so
  have sm := eng.small _ trivial ok
  have bm := M.1
  have bp := h.priv_ok.1
  have sa : pub.size = a := by rw [ha, size_zeros]
  have sb : sec.size = b := by rw [hb, size_zeros]
  have bpub : Bnd pub 256 := ha ▸ Bnd.zeros (by decide)
  have bsec : Bnd sec 256 := hb ▸ Bnd.zeros (by decide)
  have lo' := M.2.2.1
  have hi' := M.2.2.2.1
  vc_start
  vc_step 1
  vc_call (fun ft ht => j_keyed.spec O ft hd ht P0 ok so)
  obtain ⟨k1, k2, k3, -⟩ := h_j_keyed
  vc_call (room_spec O U t r.2.i hd _ _ P0 ok)
  obtain ⟨P1, w1, w2, w3, w4, w5⟩ := h_j_room
  have bh1 := P1.bnd
  have EK := M.2.2
  rw [k3] at EK
  vc_call (eks_spec O eks msg _ _ lo hi P1 bm k1 ⟨k2, hl⟩ EK)
  rw [← k3] at h_j_eks
  vc_split
  rotate_left
  · vc
    rw [w5, h_j_eks, and3] at hc
    exact ⟨sz_hd, bh1, by omega, fun c => absurd c hc, fun _ => ⟨rfl, rfl, ha, hb⟩⟩
  rw [w5, h_j_eks, and3] at hc
  obtain ⟨f1, f2, f3, f4⟩ : (_ : Prop) ∧ _ ∧ _ ∧ _ := hc.2.1
  have sc := hc.1
  obtain ⟨s1, s2, s3⟩ := secret_parts h.seed_ok.1.1 h.seed_ok.2.1
  have le := Kem.length_ek seed
  have zm : 1568 ≤ msg.size := by have := M.2.1.1; omega
  obtain ⟨disk, pv, dk⟩ := h.priv_ok.2
  rw [e2] at pv
  have df : ∀ y, disk = some y → FileOk W p y := fun y e => e2 ▸ h.file_ok y (dk.elim (fun c => c ▸ e) fun c => by rw [c.1] at e; cases e)
  have zp : 1632 ≤ priv.size := by rw [size_of_toList pv, List.length_append, s1]; omega
  have em : (slice msg 0 1568).toList = (keyGen seed).1 := le ▸ M.2.1.slice
  have eh : (slice priv 1568 64).toList = hedge := by rw [toList_slice, pv, s3]
  have tk1 := h.tk_ok
  rw [e1, show r.2.name = nm by rw [hr]; rfl] at tk1
  have ztk := tk1.2.1
  have btk := tk1.2.2
  have zkt := h.kt_ok.1
  have bkt := h.kt_ok.2.1
  have ei : r.2.i.val / 128 = (decide (t.kind = .reshare ∧ p.1 = t.newDesc)).toNat := by
    rw [hr]; have := p.2.isLt
    show (if decide (t.kind = .reshare ∧ p.1 = t.newDesc) = true then newId p.2 else oldId p.2).val / 128 = _
    split
    · next c => rw [c]; show (128 + p.2.val) / 128 = 1; omega
    · next c => rw [Bool.not_eq_true] at c; rw [c]; show p.2.val / 128 = 0; omega
  vc_step 1
  have l1 : load64_r = word hd 288 := h_load64.1.trans (le_slice_zero (Nat.le_refl _))
  vc_step 2
  have l2 : load64_r_2 = word hd 272 := h_load64.1.trans (le_slice_zero (Nat.le_refl _))
  vc_step 1
  vc_call (load_spec O W p disk _ sec priv hd sz_hd s1 pv bp df bsec (by omega))
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h_j_load
  vc_call (drawn_spec O T t.byte (decide (t.kind = .reshare ∧ p.1 = t.newDesc)) sec hd (slice msg 0 1568) (slice priv 1568 64) coins x sz_hd
    ⟨P1.par.1.trans (kind_byte U t).1, (kind_byte U t).2⟩ ⟨bh1 2, P1.par.2.1 ▸ ei⟩ ⟨size_slice (by omega), bm.slice⟩ ⟨size_slice (by omega), bp.slice⟩
    ⟨sc, bc⟩ a2 (by omega))
  rw [em, eh] at h_j_drawn
  obtain ⟨b1, b2, b3, b4, b5⟩ := h_j_drawn
  vc_call (caps_spec O T hN t nm _ eks sec msg hd tk to lo hi (x + 64) P1 so bm k1 ⟨k2, hl⟩ EK (e1 ▸ h.adm.task) tk1.1
    ⟨b3, by simp [derive, Big.take, tab, KCall.len]⟩ b2 (by omega))
  rw [← k3] at h_j_caps
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h_j_caps
  have esv : r.2.sv = derive os (derive os hedge (.draw t.byte (decide (t.kind = .reshare ∧ p.1 = t.newDesc)) (num (coins.toList.drop 64))
    (yAt coins.toList 0))) (.sv (keyGen seed).1 (num (coins.toList.drop 64))) := by rw [hr]; rfl
  have eno : r.2.nonce = (os.ro (.key (derive os hedge (.draw t.byte (decide (t.kind = .reshare ∧ p.1 = t.newDesc)) (num (coins.toList.drop 64))
    (yAt coins.toList 0))) (.nonce (keyGen seed).1 (num (coins.toList.drop 64))))).y := by rw [hr]; rfl
  have lsv : r.2.sv.length = 64 := by rw [esv]; simp [derive, Big.take, tab, KCall.len]
  rw [← esv] at b3 c3 c4 c5 c6
  rw [← eno] at b4
  have ect : r.2.cts = capsOf os r.2.sv t nm r.2.i eks (keyPlaces (U.par t) r.2.i) := by rw [hr]; rfl
  have cl : ∀ c ∈ r.2.cts, c.2.1.length = 1568 ∧ c.2.2.length = 32 := fun c hc => caps_len (ect ▸ hc)
  have cm : r.2.cts.map (·.1) = keyPlaces (U.par t) r.2.i := by rw [ect, capsOf, List.map_map]; exact List.map_id' _
  rw [← ect] at c3 c4 c5 c6
  have eh : ∃ y, r.1 = .hello r.2.nonce (r.2.cts.map fun x => (x.1, x.2.1)) ∧ y = 0 := ⟨0, by rw [hr]; rfl, rfl⟩
  obtain ⟨-, eh, -⟩ := eh
  have eo : outOf r.1 = bytesOf r.2.nonce ++ r.2.cts.flatMap (·.2.1) := by rw [eh, outOf, List.flatMap_map]
  have epk : r.2.pk = (file.map (·.pk)).getD fun _ => [] := by rw [hr]; rfl
  have esh : r.2.share = if r.2.i ∈ (U.par t).S then (file.map (·.share)).getD .nil else .nil := by rw [hr]; rfl
  have edk : r.2.dk = (keyGen seed).2 := by rw [hr]; rfl
  have fr : (r.2.rid = none ∧ r.2.cs = none ∧ r.2.t = .init ∧ r.2.ω = zeroOm ∧ r.2.round = 1 ∧ r.2.phases = [] ∧ r.2.key = none) ∧ r.2.dead = false := by
    rw [hr]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have en : r.2.name = nm := by rw [hr]; rfl
  clear hr esv eno ect ei
  subst e1 e2 en
  have nl : (bytesOf r.2.nonce).length = 64 := by simp [bytesOf]
  have ln := length_flat (n := 1568) fun c hc => (cl c hc).1
  have N : Has sec x (bytesOf r.2.nonce) := b4.keep c1 fun k _ _ => c7 k (.inr ⟨by omega, by omega⟩)
  have HO : Has sec x (outOf r.1) := by rw [eo, has_append, nl]; exact ⟨N, c5⟩
  have kp : ∀ k, k < 1576 ∨ (1640 ≤ k ∧ k < 38568) ∨ (46760 ≤ k ∧ k < x) → rd sec k = rd sec_1 k := fun k hk =>
    (c7 k (by omega)).trans (b5 k (by omega))
  vc
  have lo : (outOf r.1).length = n := by rw [eo, List.length_append, nl, ln]; omega
  vc_for Bnd hd 256 ∧ (∀ k, k < i → rd hd (416 + k) = rd sec (x + k)) ∧ ∀ k, k < 416 ∨ 480 ≤ k → rd hd k = rd hd₀ k
  · exact ⟨bh1, nofun, fun _ _ => rfl⟩
  · vc
    refine ⟨inv.1.wr (c2 _), fun k hk => ?_, fun k hk => by rw [rd_wr_ne (by omega)]; exact inv.2.2 k hk⟩
    rw [rd_wr]; split
    · rw [show k = i by omega]
    · exact inv.2.1 k (by omega)
  vc_call (j_put64.spec O (slice hd 296 8) tk.size (size_slice (by omega)) (by omega))
  vc
  have es : (slice sec x n).toList = outOf r.1 := lo ▸ HO.slice
  have sn : (slice sec x n).size = n := size_slice (by omega)
  have rS : ∀ k, k < n → rd (slice sec x n) k = rd sec (x + k) := fun k hk => rd_slice_lt hk
  have bS : Bnd (slice sec x n) 256 := c2.slice
  have bE : Bnd (slice msg 0 1568) 256 := bm.slice
  have BH : Bnd (splice hd 296 hd') 256 := inv.1.splice (Pf.bnd_of_bytes h_j_put64 (le_bytes 8 _))
  have H8 : Has (splice hd 296 hd') 296 (Moulin.le 8 tk.size) := h_j_put64 ▸ Has.splice (by omega)
  have rH : ∀ k, k < 296 ∨ 304 ≤ k → rd (splice hd 296 hd') k = rd hd k := fun k hk => rd_splice_out (by omega)
  rw [es]
  generalize splice hd 296 hd' = H at *
  generalize slice msg 0 1568 = E at *
  generalize slice sec x n = S at *
  have r1 : ∀ k, k < 296 ∨ (304 ≤ k ∧ k < 416) ∨ 480 ≤ k → rd H k = rd hd_1 k := fun k hk => (rH k (by omega)).trans (inv.2.2 k (by omega))
  have r0 : ∀ k, k < 272 ∨ (304 ≤ k ∧ k < 416) → rd H k = rd hd_0 k := fun k hk => (r1 k (by omega)).trans (w4 k (by omega))
  have v1 : word H 272 = word hd_1 272 := word_same fun k hk => r1 _ (by omega)
  have v2 : word H 280 = word hd_1 280 := word_same fun k hk => r1 _ (by omega)
  have v3 : word H 288 = word hd_1 288 := word_same fun k hk => r1 _ (by omega)
  have bF : Bnd (wr (splice (splice (splice (splice (splice pub o S) 8736 H) 1 kt) 9344 E) 10912 tk) 0 1) 256 :=
    (((((bpub.splice bS).splice BH).splice bkt).splice bE).splice btk).wr (by decide)
  generalize hF : wr (splice (splice (splice (splice (splice pub o S) 8736 H) 1 kt) 9344 E) 10912 tk) 0 1 = F at *
  have sF : F.size = a := by rw [← hF]; simp only [size_wr, size_splice, sa]
  have q0 : rd F 0 = 1 := by rw [← hF]; exact rd_wr_same (by simp only [size_splice]; omega)
  have q1 : ∀ k, k < 8736 → rd F (1 + k) = rd kt k := fun k hk => by
    rw [← hF, rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_add (by omega) (by simp only [size_splice]; omega)]
  have q2 : ∀ k, 1 ≤ k → k < 608 → rd F (8736 + k) = rd H k := fun k _ hk => by
    rw [← hF, rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega),
      rd_splice_add (by omega) (by simp only [size_splice]; omega)]
  have q3 : ∀ k, k < 1568 → rd F (9344 + k) = rd E k := fun k hk => by
    rw [← hF, rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_add (by omega) (by simp only [size_splice]; omega)]
  have q4 : ∀ k, k < tk.size → rd F (10912 + k) = rd tk k := fun k hk => by
    rw [← hF, rd_wr_ne (by omega), rd_splice_add hk (by simp only [size_splice]; omega)]
  have q5 : ∀ k, 17376 ≤ k → rd F k = rd (splice pub o S) k := fun k hk => by
    rw [← hF, rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega)]
  have whole : ∀ v : Vec, Has v 0 v.toList := fun v => ⟨by simp, by rw [cut, List.drop_zero, List.take_length]⟩
  have FO : Has F (108800 + word H 272) (outOf r.1) := has_move HO (by omega) fun k hk => by
    rw [q5 _ (by omega), show 108800 + word H 272 = o by omega, rd_splice_add (by omega) (by omega), rS k (by omega)]
  have tl : tk.size = (encTask r.2.hd r.2.name).length := size_of_toList tk1.1
  have hh := h.head
  have lh := hh.1
  have lh' : (Moulin.head W (Fin.ofNat (2 ^ 64) r.2.p.1) ++ [r.2.p.2.val]).length = 13 := by rw [List.length_append, length_head]; rfl
  refine ⟨sz_pub'_0, BH, by omega, fun _ => ⟨rfl, lo.symm, by omega, FO, q0, Left.state (seed := seed) (file := file) (hd := H) (kt := kt) os ⟨h.adm,
    by rw [sF, sz_sec]; exact hc.2.1, params_same P1 hl sz_pub'_0 BH fun k _ hk => r1 k (by omega),
    ⟨by omega, by omega, by omega, (word_of_has H8 (by omega)).trans tl⟩,
    ⟨(r0 9 (by omega)).trans h.low.1, (r0 11 (by omega)).trans h.low.2.1, (r0 12 (by omega)).trans h.low.2.2⟩,
    has_move hh (by omega) fun k hk => r0 _ (by omega),
    has_move N (by omega) fun k hk => (rH _ (by omega)).trans (inv.2.1 k (by omega)), ⟨bF, c2⟩, ⟨q0, q1, q2⟩, ⟨zkt, h.kt_ok.2.2⟩,
    ⟨h.seed_ok.1, edk, has_move (em ▸ whole E) (by omega) fun k hk => by rw [q3 k (by omega), Nat.zero_add], ?_⟩,
    has_move (tk1.1 ▸ whole tk) (by omega) fun k hk => by rw [q4 k (by omega), Nat.zero_add], ⟨fun k x1 x2 => ?_, fun k x1 x2 => ?_⟩,
    fr.1, ⟨fr.2, (kp _ (by omega)).trans a4⟩, ⟨b3.keep c1 fun k _ _ => c7 k (by omega), lsv⟩,
    ⟨cm, fun c hc => ⟨(cl c hc).1, (cl c hc).2, c6 c hc⟩, ?_⟩, fun j x1 x2 x3 => ?_, fun x1 x2 => ?_⟩, _, _, eh⟩, fun c => absurd hc c⟩
  · rw [edk, ← s2]
    exact a3.keep (by omega) fun k _ hk => kp k (by have := Nat.lt_of_lt_of_le hk (Nat.add_le_add_left (List.length_take_le ..) _); omega)
  · rw [q5 k x1, rd_splice_out (by omega), ha, rd_zeros]
  · rw [kp k (by omega), a6 k x1, hb, rd_zeros]
  · rw [eo, has_append, nl] at FO; exact FO.2
  · obtain ⟨fs, j', rfl, y1, y2⟩ := h.old j x1 x2 x3
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 fs
    have de : disk = some y := dk.elim id fun c => absurd (c.2.1 _ x1 x2) x3
    have ly := ((df y de).pk j' y1 y2).1
    have := j'.isLt
    rw [epk]
    exact ⟨((a5 y de).1 j' y1 y2).keep (by omega) fun k _ _ => kp k (by omega), ly⟩
  · obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (h.held x1 x2)
    have de : disk = some y := dk.elim id fun c => absurd x2 (c.2.2 x1)
    have := (a5 y de).2 (by
      rw [P1.par.2.2.2.2.2.2.2.2, P1.par.2.2.2.2.2.2.1, Par.places, List.idxOf_append, if_pos x2]; exact List.idxOf_lt_length_of_mem x2)
    rw [esh, if_pos x2]
    exact ⟨Wd.keep (s := 8) this.1 (by omega) fun k _ _ => kp k (by omega), Wd.keep (s := 4) this.2 (by omega) fun k _ _ => kp k (by omega)⟩
end Threshold.JPf.Ora
